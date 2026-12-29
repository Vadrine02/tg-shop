"""
vadrine — серверна частина Telegram Mini App (aiogram 3 + SQLite + aiohttp).

Що вміє бот:
  • /start відкриває Mini App через нижню клавіатуру (щоб працював sendData);
  • реферальна система: /start ref_<id> дає запросившому +1 спробу колеса;
  • адмін видає прокрути: /give <id або @username> [кількість], /giveall <кількість>, /spins;
  • крутити можна, поки є спроби; новий виграш замінює попередній промокод;
  • сам визначає виграш колеса (шанси на сервері, клієнт підробити не може);
  • промокод живе 24 години і видаляється з бази: після замовлення АБО через 24 год;
  • через 30 хвилин нагадує про покинутий кошик;
  • зберігає все (користувачі, спроби колеса, замовлення, каталог) у локальному файлі SQLite — vadrine.db;
  • відстежує посилки Нової Пошти за ТТН: /setttn (адмін) + кнопка «Відстежити посилку» в Mini App;
  • каталог товарів лежить у базі й змінюється командами /products, /toggleproduct, /setprice, /setdiscount, /saleall (без перезапуску);
  • промокоди адміна (/addpromo, /promos, /delpromo) діють окремо від бонусів Колеса: один бонус на замовлення;
  • статистика активності (/stats): last_seen_at оновлює middleware та /api/ping Mini App;
  • розсилки (/broadcast): текст, фото або альбом із підписом усім користувачам, із прев'ю та підтвердженням;
  • показує історію замовлень: /myorders у чаті та вкладка «Мої замовлення» в Mini App;
  • приймає замовлення з Mini App (F.web_app_data), перераховує суму сам і
    шле красиве повідомлення адміну та подяку клієнту.

Встановлення:  pip install -U aiogram        (aiohttp встановиться разом з ним)
Запуск:        python bot.py

────────────────────────────────────────────────────────────────────
ЯК ЦЕ ПРАЦЮЄ (коротко)
Mini App, відкритий кнопкою клавіатури, не може написати боту до sendData(),
а sendData() закриває додаток. Тому прокрутку колеса та зміни кошика Mini App
відправляє на HTTP-API цього ж бота (він уже відкритий на Render як Web Service).
Бот підписує посилання на Mini App для кожного користувача (параметри uid та sig),
і по цьому підпису API знає, хто звертається.
Саме замовлення, як і раніше, йде через sendData → F.web_app_data.
────────────────────────────────────────────────────────────────────
"""

from __future__ import annotations

import asyncio
import hashlib
import hmac
import html
import io
import json
import logging
import os
import re
import secrets
import sqlite3
import tempfile
import threading
import time
import weakref
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from urllib.parse import parse_qsl, urlencode, urlparse
from zoneinfo import ZoneInfo

import aiohttp                # встановлюється разом з aiogram
from aiohttp import web
from aiogram import BaseMiddleware, Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.exceptions import (TelegramAPIError, TelegramBadRequest, TelegramForbiddenError, TelegramNetworkError,
                                TelegramRetryAfter)
from aiogram.filters import Command, CommandObject, CommandStart, StateFilter
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.types import (BotCommand, BotCommandScopeChat, BotCommandScopeDefault, CallbackQuery, FSInputFile,
                           InlineKeyboardButton, InlineKeyboardMarkup, InputMediaPhoto,
                           KeyboardButton, Message, ReplyKeyboardMarkup, WebAppInfo)

# ======================================================================
# НАЛАШТУВАННЯ — ВСТАВТЕ СВОЇ ДАНІ
# Найкраще задати їх у Render → Environment (так токен не потрапить на GitHub),
# але можна вписати й прямо сюди замість текстів у лапках.
# ======================================================================

# 1) Токен бота від @BotFather.
BOT_TOKEN = os.getenv("BOT_TOKEN", "ВСТАВТЕ_ТОКЕН_БОТА")

# 2) Ваш Telegram ID (число) — на нього приходитимуть замовлення.
#    Дізнатись: бот @userinfobot. Обов'язково натисніть /start у своєму боті!
ADMIN_ID = int(os.getenv("ADMIN_ID", "123456789"))

# 3) ПОСИЛАННЯ НА ВАШ MINI APP НА GITHUB PAGES (HTTPS, без параметрів).
#    Приклад: https://vadrine02.github.io/vadrine/
WEBAPP_URL = os.getenv("WEBAPP_URL", "https://vadrine02.github.io/tg-shop/")

# 4) Публічна адреса цього бота на Render, напр. https://vadrine-bot.onrender.com
#    Render сам задає змінну RENDER_EXTERNAL_URL, тому зазвичай нічого вписувати не треба.
PUBLIC_URL = (os.getenv("PUBLIC_URL") or os.getenv("RENDER_EXTERNAL_URL") or "").rstrip("/")

# 5) БАЗА ДАНИХ — локальний файл SQLite (vadrine.db): користувачі, спроби колеса, промокоди,
#    замовлення й каталог товарів. Шлях можна змінити змінною DB_PATH.
#    УВАГА (Render Free): диск там ТИМЧАСОВИЙ — файл стирається при кожному деплої та перезапуску.
#    Тоді спроби колеса й історія замовлень скидаються, а каталог знову наповнюється з SEED_PRODUCTS.
#    Щоб дані жили: підключіть Render Disk (платний) і вкажіть DB_PATH=/var/data/vadrine.db.
#    Страховка: адмін-команда /backup надсилає вам у чат свіжу копію бази.
DB_PATH = os.getenv("DB_PATH", "vadrine.db")

# Секрет для підписів посилань Mini App. Не задано — використовується BOT_TOKEN. Змінивши SIG_SECRET, ви миттєво
# «відкликаєте» всі раніше видані посилання (клієнти отримають нове після /start). Підписи не зберігаються в БД.
SIG_SECRET = os.getenv("SIG_SECRET", "").strip()
# Telegram initData: якщо Mini App його передає (X-Tg-Init-Data), сервер перевіряє підпис і прив'язує запит до користувача.
# REQUIRE_INIT_DATA=1 — вимагати його завжди (вмикайте, лише переконавшись, що ваші клієнти передають initData:
# для Mini App з кнопки клавіатури він буває порожнім).
REQUIRE_INIT_DATA = os.getenv("REQUIRE_INIT_DATA", "").strip().lower() in ("1", "true", "yes")
INIT_DATA_MAX_AGE = int(os.getenv("INIT_DATA_MAX_AGE", str(24 * 3600)))

TURSO_URL = os.getenv("TURSO_DATABASE_URL") or os.getenv("TURSO_URL", "").strip()
TURSO_TOKEN = os.getenv("TURSO_AUTH_TOKEN") or os.getenv("TURSO_TOKEN", "").strip()

# 6) Реквізити для оплати бот НЕ надсилає і в коді не зберігає: їх клієнту надсилає менеджер (див. client_text).

# 7) Ключ API Нової Пошти — НЕОБОВ'ЯЗКОВО. Публічне відстеження за ТТН зазвичай працює й без ключа.
#    Якщо Нова Пошта почне повертати помилку — отримайте безкоштовний ключ у особистому кабінеті
#    business.novaposhta.ua (Налаштування → Безпека → Ключі API) і вкажіть його тут або в Render → Environment.
NP_API_KEY = os.getenv("NP_API_KEY", "").strip()

# 8) Ключ ImgBB для завантаження фото товарів з адмін-діалогів (/addproduct, /editproduct).
#    Безкоштовний ключ: https://api.imgbb.com/  → «Get API key». Задайте в Render → Environment: IMGBB_API_KEY.
IMGBB_API_KEY = os.getenv("IMGBB_API_KEY", "ВСТАВТЕ_КЛЮЧ_IMGBB").strip()
IMGBB_URL = "https://api.imgbb.com/1/upload"

# ----------------------------------------------------------------------
# Бізнес-налаштування (мають збігатися з index.html)
# ----------------------------------------------------------------------
# Початковий каталог. Використовується ЛИШЕ один раз: коли таблиця products у базі порожня,
# бот заповнює її цими товарами. Далі каталогом керуєте з чату: /products, /toggleproduct, /setprice.
SEED_PRODUCTS = [
    # id — латиницею, без пробілів. img — посилання на фото (https://…) або шлях у репозиторії (images/назва.jpg);
    # порожній img — на картці показується емодзі. Фото можна змінити й командою /setimg.
    {"id": "bracelet1",  "name": "Vivienne Westwood Mayfair Bas Relief Bracelet", "price": 549, "emoji": "📿", "desc": "Фірмовий браслет Mayfair Bas Relief", "img": "https://vadrine02.github.io/tg-shop/images/bracelet1.jpg"},
    {"id": "necklace1",  "name": "Vivienne Westwood Mayfair Large Orb Pendant Necklace", "price": 399, "emoji": "💎", "desc": "Підвіска Large Orb", "img": "https://vadrine02.github.io/tg-shop/images/necklace1.jpg"},
    {"id": "necklace2",  "name": "Vivienne Westwood Mini Bas Relief Pendant Necklace чорний", "price": 399, "emoji": "💎", "desc": "Чорна підвіска Mini Bas Relief", "img": "https://vadrine02.github.io/tg-shop/images/necklace2.jpg"},
    {"id": "necklace3",  "name": "Vivienne Westwood Mini Bas Relief Pendant Necklace рожевий", "price": 399, "emoji": "💎", "desc": "Рожева підвіска Mini Bas Relief", "img": "https://vadrine02.github.io/tg-shop/images/necklace3.jpg"},
    {"id": "necklace4",  "name": "Vivienne Westwood Mini Bas Relief Pendant Necklace фіолетовий", "price": 399, "emoji": "💎", "desc": "Фіолетова підвіска Mini Bas Relief", "img": "https://vadrine02.github.io/tg-shop/images/necklace4.jpg"},
    {"id": "necklace5",  "name": "Vivienne Westwood Mini Bas Relief Pendant Necklace прозорий", "price": 399, "emoji": "💎", "desc": "Прозора підвіска Mini Bas Relief", "img": "https://vadrine02.github.io/tg-shop/images/necklace5.jpg"},
    {"id": "necklace6",  "name": "Vivienne Westwood Mini Bas Relief Pendant Necklace червоний", "price": 399, "emoji": "💎", "desc": "Червона підвіска Mini Bas Relief", "img": "https://vadrine02.github.io/tg-shop/images/necklace6.jpg"},
    {"id": "necklace7",  "name": "Vivienne Westwood Mini Bas Relief Pendant Necklace блакитний", "price": 399, "emoji": "💎", "desc": "Блакитна підвіска Mini Bas Relief", "img": "https://vadrine02.github.io/tg-shop/images/necklace7.jpg"},
    {"id": "necklace8",  "name": "Кулон Vivienne Westwood", "price": 299, "emoji": "💎", "desc": "Кулон Vivienne Westwood", "img": "https://vadrine02.github.io/tg-shop/images/necklace8.jpg"},
    {"id": "necklace9",  "name": "Кулон скріпка Vivienne Westwood", "price": 299, "emoji": "📎", "desc": "Кулон-скріпка Vivienne Westwood", "img": "https://vadrine02.github.io/tg-shop/images/necklace9.jpg"},
    {"id": "bracelet2",  "name": "Vivienne Westwood Lucrece Safety Pin Orb Bracelet", "price": 449, "emoji": "📿", "desc": "Браслет Lucrece Safety Pin Orb", "img": "https://vadrine02.github.io/tg-shop/images/bracelet2.jpg"},
    {"id": "necklace10", "name": "Vivienne Westwood Bat Wing Orb Necklace", "price": 399, "emoji": "🦇", "desc": "Підвіска Bat Wing Orb", "img": "https://vadrine02.github.io/tg-shop/images/necklace10.jpg"},
    {"id": "earrings1",  "name": "Сережки Vivienne Westwood", "price": 299, "emoji": "✨", "desc": "Сережки Vivienne Westwood", "img": "https://vadrine02.github.io/tg-shop/images/earrings1.jpg"},
    {"id": "necklace11", "name": "Vivienne Westwood Ornamental Small Orb Pendant Necklace чорний", "price": 449, "emoji": "💎", "desc": "Чорна підвіска Ornamental Small Orb", "img": "https://vadrine02.github.io/tg-shop/images/necklace11.jpg"},
    {"id": "necklace12", "name": "Vivienne Westwood Ornamental Small Orb Pendant Necklace фіолетовий", "price": 449, "emoji": "💎", "desc": "Фіолетова підвіска Ornamental Small Orb", "img": "https://vadrine02.github.io/tg-shop/images/necklace12.jpg"},
    {"id": "necklace13", "name": "Vivienne Westwood New Small Orb Pendant Necklace червоний", "price": 499, "emoji": "💎", "desc": "Червона підвіска New Small Orb", "img": "https://vadrine02.github.io/tg-shop/images/necklace13.jpg"},
    {"id": "necklace14", "name": "Vivienne Westwood New Small Orb Pendant Necklace синій", "price": 499, "emoji": "💎", "desc": "Синя підвіска New Small Orb", "img": "https://vadrine02.github.io/tg-shop/images/necklace14.jpg"},
    {"id": "necklace15", "name": "Vivienne Westwood New Small Orb Pendant Necklace чорний", "price": 499, "emoji": "💎", "desc": "Чорна підвіска New Small Orb", "img": "https://vadrine02.github.io/tg-shop/images/necklace15.jpg"},
    {"id": "wallet1",    "name": "Vivienne Westwood Vintage Water Orb Tri-Fold Wallet", "price": 1299, "emoji": "👛", "desc": "Шкіряний гаманець Tri-Fold", "img": "https://vadrine02.github.io/tg-shop/images/wallet1.jpg"},
    {"id": "necklace16", "name": "Pandora Sparkling Heart Collier Necklace", "price": 499, "emoji": "💖", "desc": "Кольє Pandora Sparkling Heart", "img": "https://vadrine02.github.io/tg-shop/images/necklace16.jpg"},
    {"id": "clutch1",    "name": "Zadig & Voltaire Rock Clutch White", "price": 1399, "emoji": "👜", "desc": "Білий клатч Zadig & Voltaire Rock", "img": "https://vadrine02.github.io/tg-shop/images/clutch1.jpg"},
    {"id": "clutch2",    "name": "Zadig & Voltaire Rock Clutch Black", "price": 1399, "emoji": "👜", "desc": "Чорний клатч Zadig & Voltaire Rock", "img": "https://vadrine02.github.io/tg-shop/images/clutch2.jpg"},
    {"id": "clutch3",    "name": "Zadig & Voltaire Rock Quilted Leather Clutch White", "price": 1399, "emoji": "👜", "desc": "Стьобаний білий клатч Zadig & Voltaire", "img": "https://vadrine02.github.io/tg-shop/images/clutch3.jpg"},
    {"id": "clutch4",    "name": "Zadig & Voltaire Rock Quilted Leather Clutch Black", "price": 1399, "emoji": "👜", "desc": "Стьобаний чорний клатч Zadig & Voltaire", "img": "https://vadrine02.github.io/tg-shop/images/clutch4.jpg"},
    {"id": "clutch5",    "name": "Zadig & Voltaire Rock Studs Clutch", "price": 1699, "emoji": "👜", "desc": "Клатч Zadig & Voltaire із заклепками", "img": "https://vadrine02.github.io/tg-shop/images/clutch5.jpg"},
]

# Призи колеса. weight = шанс у % (сума 100).
PRIZES = {
    "TRY_AGAIN":   {"title": "Без виграшу — спробуйте ще раз",                   "weight": 20},
    "WESTWOOD":    {"title": "Безкоштовний кулон Vivienne Westwood у подарунок", "weight": 3},
    "VAD10":       {"title": "Знижка 10%",                                       "weight": 30},
    "SECOND20":    {"title": "Знижка 20% на другий товар",                       "weight": 25},
    "VAD15":       {"title": "Знижка 15%",                                       "weight": 7},
    "FREESHIP600": {"title": "Безкоштовна доставка від 600 ₴",                    "weight": 15},
}
assert sum(p["weight"] for p in PRIZES.values()) == 100, "Сума ваг призів колеса має дорівнювати 100"

# TRY_AGAIN — «без виграшу»: спроба списується, але промокод НЕ видається і в таблицю promos нічого не пишеться.
NO_PRIZE = "TRY_AGAIN"
# Застарілі коди: промокоди, видані ДО оновлення колеса, діють до 24 год і мають коректно обраховуватись.
LEGACY_PROMO_TITLES = {"3FOR2": "Акція «1+1=3» (архівна)"}


def prize_title(code: str) -> str:
    return PRIZES.get(code, {}).get("title") or LEGACY_PROMO_TITLES.get(code) or str(code)

# Вартість доставки в суму замовлення НЕ входить: Нова Пошта бере її за своїм тарифом.
# Приз FREESHIP600 означає, що відправлення (від суми нижче) оплачуєте ви.
FREE_SHIP_FROM = 600         # ₴, поріг для FREESHIP600
PROMO_TTL = 24 * 60 * 60     # життя промокоду: 24 години
REMINDER_DELAY = 30 * 60     # нагадування про кошик: 30 хвилин
DEFAULT_SPINS = 1            # скільки спроб у НОВОГО користувача (хочете більше — поставте 3, 5…)
MAX_REFERRALS = 10           # ліміт бонусних спроб за запрошення (захист від накруток)
ONLINE_WINDOW = 300             # «онлайн зараз» = активність за останні 5 хвилин
ACTIVITY_THROTTLE = 20         # не частіше разу на 20 с пишемо last_seen_at одного користувача (економимо БД)
MAX_QTY = 20                 # максимум штук одного товару в замовленні
MAX_ORDER_LINES = 30         # максимум різних позицій в одному замовленні

PAYMENTS = {
    "cod":  "Післяплата (передплата 100 ₴, решта при отриманні)",
    "iban": "Повна оплата на рахунок IBAN",
}
PAYMENT_SHORT = {"cod": "Післяплата", "iban": "Оплата на IBAN"}   # для списків замовлень
PREPAYMENT = 100             # ₴, передплата при післяплаті

# ======================================================================

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(name)s: %(message)s")
log = logging.getLogger("vadrine")

router = Router()
# Усі повідомлення обробляються ЛИШЕ в приватному чаті з ботом: адмін-команди (/backup, /products, /spins …) не можуть
# випадково «злити» базу чи дані клієнтів у груповий чат, куди бота можуть додати сторонні.
router.message.filter(F.chat.type == "private")


# ----------------------------------------------------------------------
# Допоміжні функції
# ----------------------------------------------------------------------
def esc(value: object) -> str:
    return html.escape(str(value), quote=False)


def money(value: int) -> str:
    return f"{value:,}".replace(",", " ") + " ₴"


def plural(n: int, one: str, few: str, many: str) -> str:
    a, b = n % 10, n % 100
    if a == 1 and b != 11:
        return one
    if 2 <= a <= 4 and not 12 <= b <= 14:
        return few
    return many


def human_left(seconds: int) -> str:
    """Скільки лишилось: «23 години», «45 хвилин»."""
    seconds = max(0, int(seconds))
    hours, minutes = seconds // 3600, (seconds % 3600) // 60
    if hours >= 1:
        return f"{hours} {plural(hours, 'година', 'години', 'годин')}"
    minutes = max(1, minutes)
    return f"{minutes} {plural(minutes, 'хвилина', 'хвилини', 'хвилин')}"


try:
    KYIV = ZoneInfo("Europe/Kyiv")
except Exception:
    try:
        KYIV = ZoneInfo("Europe/Kiev")
    except Exception:                      # немає бази часових поясів
        KYIV = timezone(timedelta(hours=3))


def fmt_dt(ts: int) -> str:
    return datetime.fromtimestamp(ts, KYIV).strftime("%d.%m.%Y %H:%M")


def order_number(order_id: int, ts: int) -> str:
    return f"VD-{datetime.fromtimestamp(ts, KYIV).strftime('%d%m')}-{order_id}"


def make_sig(user_id: int) -> str:
    """Підпис користувача для посилання на Mini App (HMAC від SIG_SECRET або, якщо його нема, від токена бота)."""
    key = (SIG_SECRET or BOT_TOKEN).encode()
    return hmac.new(key, f"vadrine:{user_id}".encode(), hashlib.sha256).hexdigest()[:32]


def check_sig(user_id: int, sig: object) -> bool:
    try:
        given = str(sig or "").encode("ascii")           # не-ASCII → не підпис (раніше compare_digest падав з TypeError → 500)
    except UnicodeEncodeError:
        return False
    return hmac.compare_digest(make_sig(user_id).encode(), given)


def verify_init_data(raw: str, max_age: int | None = None) -> int | None:
    """Перевіряє Telegram initData (HMAC-SHA256 з ключем HMAC("WebAppData", BOT_TOKEN), свіжість auth_date).
    Повертає id користувача або None, якщо підпис хибний / дані застарілі."""
    try:
        pairs = dict(parse_qsl(raw or "", keep_blank_values=True, strict_parsing=True))
    except ValueError:
        return None
    received = pairs.pop("hash", "")
    if not received:
        return None
    check = "\n".join(f"{k}={v}" for k, v in sorted(pairs.items()))
    secret = hmac.new(b"WebAppData", BOT_TOKEN.encode(), hashlib.sha256).digest()
    expected = hmac.new(secret, check.encode(), hashlib.sha256).hexdigest()
    if not hmac.compare_digest(expected.encode(), received.encode("ascii", "ignore")):
        return None
    try:
        age = time.time() - int(pairs.get("auth_date", "0"))
        if age > (INIT_DATA_MAX_AGE if max_age is None else max_age) or age < -300:
            return None
        return int(json.loads(pairs.get("user", "{}"))["id"])
    except (ValueError, KeyError, TypeError):
        return None


def webapp_url_for(user_id: int) -> str:
    """Посилання на Mini App з параметрами: хто користувач і куди слати запити."""
    params = {"uid": user_id, "sig": make_sig(user_id)}
    if PUBLIC_URL:
        params["api"] = PUBLIC_URL
    sep = "&" if "?" in WEBAPP_URL else "?"
    return f"{WEBAPP_URL}{sep}{urlencode(params)}"


# Текст ПОСТІЙНОЇ кнопки в чаті. Він однаковий у ВСІХ повідомленнях бота (привітання, замовлення,
# нагадування, сповіщення про ТТН), тому кнопка завжди відкриває каталог магазину. НЕ змінюйте його
# під окремі повідомлення — інакше кнопка в чаті «перефарбується» під останнє повідомлення.
WEBAPP_BUTTON_TEXT = "🛍 Відкрити vadrine"


def webapp_keyboard(user_id: int) -> ReplyKeyboardMarkup:
    # Саме KeyboardButton (а не Inline) — інакше sendData() не спрацює!
    return ReplyKeyboardMarkup(
        keyboard=[[KeyboardButton(text=WEBAPP_BUTTON_TEXT, web_app=WebAppInfo(url=webapp_url_for(user_id)))]],
        resize_keyboard=True,
        is_persistent=True,
    )


# ----------------------------------------------------------------------
# База даних SQLite (стандартна бібліотека, без додаткових залежностей)
# ----------------------------------------------------------------------
SCHEMA = """
CREATE TABLE IF NOT EXISTS users (
    user_id     INTEGER PRIMARY KEY,
    first_name  TEXT    NOT NULL DEFAULT '',
    username    TEXT,
    spins_total INTEGER NOT NULL DEFAULT 1,
    spins_used  INTEGER NOT NULL DEFAULT 0,
    referred_by INTEGER,
    referrals   INTEGER NOT NULL DEFAULT 0,
    created_at  INTEGER NOT NULL,
    blocked     INTEGER NOT NULL DEFAULT 0,
    last_seen_at INTEGER
);
CREATE TABLE IF NOT EXISTS promos (
    user_id    INTEGER PRIMARY KEY,
    code       TEXT    NOT NULL,
    issued_at  INTEGER NOT NULL,
    expires_at INTEGER NOT NULL,
    reminded   INTEGER NOT NULL DEFAULT 0
);
CREATE TABLE IF NOT EXISTS carts (
    user_id    INTEGER PRIMARY KEY,
    item_count INTEGER NOT NULL,
    updated_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS orders (
    id         INTEGER PRIMARY KEY AUTOINCREMENT,
    user_id    INTEGER NOT NULL,
    created_at INTEGER NOT NULL,
    total      INTEGER NOT NULL,
    promo_code TEXT,
    payload    TEXT    NOT NULL,
    details    TEXT,
    ttn        TEXT
);
CREATE TABLE IF NOT EXISTS products (
    id        TEXT PRIMARY KEY,
    name      TEXT    NOT NULL,
    price     INTEGER NOT NULL,
    "desc"    TEXT    NOT NULL DEFAULT '',
    img       TEXT    NOT NULL DEFAULT '',
    emoji     TEXT    NOT NULL DEFAULT '🛍',
    available INTEGER NOT NULL DEFAULT 1,
    pos       INTEGER NOT NULL DEFAULT 0,
    old_price INTEGER
);
CREATE TABLE IF NOT EXISTS promo_codes (
    code       TEXT    PRIMARY KEY,
    kind       TEXT    NOT NULL,
    value      INTEGER NOT NULL,
    max_uses   INTEGER,
    used       INTEGER NOT NULL DEFAULT 0,
    created_at INTEGER NOT NULL,
    per_user   INTEGER NOT NULL DEFAULT 1
);
CREATE TABLE IF NOT EXISTS coupon_uses (
    code    TEXT    NOT NULL,
    user_id INTEGER NOT NULL,
    used_at INTEGER NOT NULL,
    PRIMARY KEY (code, user_id)
)
"""

# Колонки вказуємо явно, щоб код не залежав від порядку полів у таблицях
USER_COLS = ("user_id", "first_name", "username", "spins_total", "spins_used", "referred_by", "referrals", "created_at")
PROMO_COLS = ("user_id", "code", "issued_at", "expires_at", "reminded")
CART_COLS = ("user_id", "item_count", "updated_at")
ORDER_COLS = ("id", "user_id", "created_at", "total", "promo_code", "payload", "details", "ttn")
PRODUCT_COLS = ("id", "name", "price", "desc", "img", "emoji", "available", "pos", "old_price")
COUPON_COLS = ("code", "kind", "value", "max_uses", "used", "created_at", "per_user")


# ----------------------------------------------------------------------
# Промокоди адміна (окремо від бонусів Колеса Фортуни)
# ----------------------------------------------------------------------
# Коди Колеса (поточні + архівні) НЕ можуть бути промокодами: ні створені адміном, ні введені клієнтом.
# Список береться з PRIZES автоматично — додасте новий приз на колесо, і він одразу захищений.
WHEEL_CODES = frozenset(PRIZES) | frozenset(LEGACY_PROMO_TITLES)
COUPON_RE = re.compile(r"[A-Z0-9_-]{3,20}")
COUPON_MAX_PERCENT = 90
COUPON_MAX_FIXED = 100_000
COUPON_MAX_USES = 1_000_000
COUPON_UNITS = ("₴", "грн", "uah")


def normalize_code(raw: object) -> str:
    """'  summer 10 ' -> 'SUMMER10' (без пробілів, верхній регістр)."""
    return re.sub(r"\s+", "", str(raw or "")).upper()[:32]


def parse_discount_token(token: str) -> tuple[str, int] | None:
    """'10%' або '10' -> ('percent', 10);  '150₴' / '150грн' / '150uah' -> ('fixed', 150).  None — якщо некоректно."""
    m = re.fullmatch(r"(\d{1,6})(%|₴|грн|uah)?", (token or "").strip().lower())
    if not m:
        return None
    value, unit = int(m.group(1)), m.group(2)
    if unit in COUPON_UNITS:
        return ("fixed", value) if 1 <= value <= COUPON_MAX_FIXED else None
    return ("percent", value) if 1 <= value <= COUPON_MAX_PERCENT else None


def coupon_label(coupon: dict) -> str:
    return f"−{coupon['value']}%" if coupon["kind"] == "percent" else f"−{money(coupon['value'])}"


COUPON_MESSAGES = {
    "used": "Ви вже користувались цим промокодом.",
    "empty": "Введіть промокод.",
    "wheel": "Коди з Колеса Фортуни не приймаються як промокоди: бонус з Колеса застосовується автоматично.",
    "not_found": "Такого промокоду не існує або він уже не діє.",
    "exhausted": "Цей промокод уже вичерпано.",
}


class PromoGone(Exception):
    """Бонус Колеса, за яким пораховано знижку, уже використано в іншому замовленні або він згорів."""


class CouponUnavailable(Exception):
    """Промокод зник або вичерпався в момент оформлення замовлення (замовлення не створюється)."""

    def __init__(self, status: str) -> None:
        super().__init__(status)
        self.status = status


def _sel(cols: tuple) -> str:
    return ", ".join(f'"{c}"' for c in cols)     # у лапках: "desc" — службове слово SQL


class Database:
    """Хмарна база Turso (libsql) або локальна SQLite з автоматичним реконнектом."""

    def __init__(self, path: str) -> None:
        self.path = path
        self.lock = threading.RLock()
        self.executor = ThreadPoolExecutor(max_workers=1, thread_name_prefix="db")
        self.executor.submit(self._connect).result()

    def _connect(self) -> None:
        if TURSO_URL:
            import libsql
            self.conn = libsql.connect(TURSO_URL, auth_token=TURSO_TOKEN)
            log.info("Успішно підключено до хмарної бази даних Turso")
        else:
            folder = os.path.dirname(os.path.abspath(self.path))
            os.makedirs(folder, exist_ok=True)
            self.conn = sqlite3.connect(self.path, check_same_thread=False)
            self.conn.execute("PRAGMA journal_mode=WAL")
            log.info("Використовується локальна база SQLite (%s)", self.path)

        for statement in SCHEMA.split(";"):
            if statement.strip():
                self.conn.execute(statement)
        self.conn.commit()
        for column in ("details", "ttn"):
            try:
                self.conn.execute(f"SELECT {column} FROM orders LIMIT 1").fetchall()
            except Exception:
                self.conn.execute(f"ALTER TABLE orders ADD COLUMN {column} TEXT")
                self.conn.commit()
        try:                                           # міграція існуючих баз: колонка pos (порядок товарів)
            self.conn.execute("SELECT pos FROM products LIMIT 1").fetchall()
        except Exception:
            self.conn.execute("ALTER TABLE products ADD COLUMN pos INTEGER NOT NULL DEFAULT 0")
            self.conn.commit()
        try:                                           # міграція: users.last_seen_at (остання активність: бот або Mini App)
            self.conn.execute("SELECT last_seen_at FROM users LIMIT 1").fetchall()
        except Exception:
            self.conn.execute("ALTER TABLE users ADD COLUMN last_seen_at INTEGER")
            # Для наявних користувачів справжня остання активність невідома. Нижня межа, яка точно правдива, — момент
            # реєстрації або останнє замовлення (ми знаємо, що людина тоді була в боті). Так /stats не стартує з нулів.
            self.conn.execute("UPDATE users SET last_seen_at = MAX(created_at, COALESCE("
                              "(SELECT MAX(o.created_at) FROM orders o WHERE o.user_id = users.user_id), 0))")
            self.conn.commit()
        try:                                           # міграція: users.blocked (1 = користувач заблокував бота — розсилки його пропускають)
            self.conn.execute("SELECT blocked FROM users LIMIT 1").fetchall()
        except Exception:
            self.conn.execute("ALTER TABLE users ADD COLUMN blocked INTEGER NOT NULL DEFAULT 0")
            self.conn.commit()
        self.conn.execute("CREATE INDEX IF NOT EXISTS idx_users_last_seen ON users(last_seen_at)")
        self.conn.commit()
        try:                                           # міграція: promo_codes.per_user (1 = код діє один раз на клієнта)
            self.conn.execute("SELECT per_user FROM promo_codes LIMIT 1").fetchall()
        except Exception:
            self.conn.execute("ALTER TABLE promo_codes ADD COLUMN per_user INTEGER NOT NULL DEFAULT 1")
            self.conn.commit()
        try:                                           # міграція існуючих баз: колонка old_price (стара ціна для знижки)
            self.conn.execute("SELECT old_price FROM products LIMIT 1").fetchall()
        except Exception:
            self.conn.execute("ALTER TABLE products ADD COLUMN old_price INTEGER")   # NULL = знижки немає; дані не чіпаються
            self.conn.commit()
        added = self.seed_products(SEED_PRODUCTS)
        if added:
            log.info("Каталог у базі був порожній — додано %s товари(ів) з SEED_PRODUCTS", added)

    def execute(self, sql: str, params: tuple = ()):
        """Виконує SQL-запит з автоматичним відновленням хмарного стріму Turso у разі розриву."""
        for attempt in range(2):
            try:
                return self.conn.execute(sql, params)
            except Exception as e:
                err_str = str(e)
                if TURSO_URL and any(err in err_str for err in ("stream not found", "Hrana", "closed")) and attempt == 0:
                    log.warning("З'єднання з Turso втрачено (%s), перепідключення...", err_str)
                    try:
                        self.conn.close()
                    except Exception:
                        pass
                    import libsql
                    self.conn = libsql.connect(TURSO_URL, auth_token=TURSO_TOKEN)
                else:
                    raise e

    def snapshot(self, dest: str) -> None:
        with self.lock:
            target = sqlite3.connect(dest)
            try:
                self.conn.backup(target)
            finally:
                target.close()

    def set_img(self, product_id: str, img: str) -> bool:
        with self.tx():
            if not self.execute("SELECT 1 FROM products WHERE id=?", (product_id,)).fetchone():
                return False
            self.execute("UPDATE products SET img=? WHERE id=?", (img, product_id))
            return True

    def add_product(self, p: dict) -> bool:
        """Додає новий товар (одразу в наявності). False — якщо товар з таким id уже є."""
        with self.tx():
            if self.execute("SELECT 1 FROM products WHERE id=?", (p["id"],)).fetchone():
                return False
            nxt = self.execute("SELECT COALESCE(MAX(pos), 0) + 1 FROM products").fetchone()[0]   # в кінець списку
            self.execute(
                'INSERT INTO products(id, name, price, "desc", img, emoji, available, pos) VALUES (?,?,?,?,?,?,1,?)',
                (p["id"], p["name"], int(p["price"]), p.get("desc", ""), p.get("img", ""), p.get("emoji", "🛍"), int(nxt)))
            return True

    def update_product(self, product_id: str, fields: dict) -> bool:
        """Оновлює поля товару (дозволено: name, price, desc, img, emoji). False — якщо товару немає
        або передано нічого дозволеного."""
        data = {k: v for k, v in fields.items() if k in ("name", "price", "desc", "img", "emoji")}
        if not data:
            return False
        with self.tx():
            if not self.execute("SELECT 1 FROM products WHERE id=?", (product_id,)).fetchone():
                return False
            sets = ", ".join(f'"{k}"=?' for k in data)            # "desc" — службове слово SQL, тому в лапках
            if "price" in data:
                sets += ", old_price=NULL"                         # нова ціна = без знижки (стара ціна не повинна «зависнути»)
            self.execute(f"UPDATE products SET {sets} WHERE id=?", (*data.values(), product_id))
            return True

    def delete_product(self, product_id: str) -> bool:
        """Остаточно видаляє товар з каталогу. Історія замовлень лишається (назви збережені в самих замовленнях)."""
        with self.tx():
            if not self.execute("SELECT 1 FROM products WHERE id=?", (product_id,)).fetchone():
                return False
            self.execute("DELETE FROM products WHERE id=?", (product_id,))
            return True

    def move_product(self, product_id: str, target) -> tuple[int, int] | None:
        """Переставляє товар у списку. target: номер позиції (1 = перший) або 'top' / 'bottom' / 'up' / 'down'.
        Повертає (нова позиція, усього товарів) або None, якщо товару немає."""
        with self.tx():
            rows = self._all("SELECT id, pos FROM products ORDER BY pos, rowid", (), ("id", "pos"))
            ids = [r["id"] for r in rows]
            if product_id not in ids:
                return None
            cur, total = ids.index(product_id), len(ids)
            if target == "top":
                new = 0
            elif target == "bottom":
                new = total - 1
            elif target == "up":
                new = max(cur - 1, 0)
            elif target == "down":
                new = min(cur + 1, total - 1)
            else:
                new = max(0, min(int(target) - 1, total - 1))
            ids.insert(new, ids.pop(cur))
            old_pos = {r["id"]: r["pos"] for r in rows}
            for i, pid in enumerate(ids, 1):           # оновлюємо лише ті товари, чия позиція змінилась
                if old_pos[pid] != i:
                    self.execute("UPDATE products SET pos=? WHERE id=?", (i, pid))
            return new + 1, total

    def close(self) -> None:
        def _close() -> None:
            with self.lock:
                self.conn.close()
        try:
            self.executor.submit(_close).result(timeout=10)
        finally:
            self.executor.shutdown(wait=False)

    @contextmanager
    def tx(self):
        with self.lock:
            try:
                yield self
                self.conn.commit()
            except Exception:
                try:
                    self.conn.rollback()
                except Exception:
                    pass
                raise

    def _one(self, sql: str, params: tuple, cols: tuple) -> dict | None:
        row = self.execute(sql, params).fetchone()
        return dict(zip(cols, row)) if row else None

    def _all(self, sql: str, params: tuple, cols: tuple) -> list[dict]:
        return [dict(zip(cols, row)) for row in self.execute(sql, params).fetchall()]

    def upsert_user(self, user_id: int, first_name: str, username: str | None) -> bool:
        with self.tx():
            exists = self.execute("SELECT 1 FROM users WHERE user_id=?", (user_id,)).fetchone()
            if exists:
                # blocked=0: людина знову пише боту (розблокувала його) — повертаємо її в розсилки
                self.execute("UPDATE users SET first_name=?, username=?, blocked=0, last_seen_at=? WHERE user_id=?",
                             (first_name, username, int(time.time()), user_id))
                return False
            now = int(time.time())
            self.execute(
                "INSERT INTO users(user_id, first_name, username, spins_total, created_at, last_seen_at) VALUES (?,?,?,?,?,?)",
                (user_id, first_name, username, DEFAULT_SPINS, now, now))
            return True

    def touch_user(self, user_id: int, now: int | None = None) -> None:
        """last_seen_at = зараз. Лише для вже наявних користувачів (рядок створює /start), нових не створює."""
        with self.tx():
            self.execute("UPDATE users SET last_seen_at=? WHERE user_id=?", (int(now or time.time()), int(user_id)))

    def activity_stats(self, now: int | None = None) -> dict:
        """Лічильники активності одним запитом. Вікна вкладені: online ⊆ day ⊆ week ⊆ month."""
        now = int(now or time.time())
        sql = ("SELECT COUNT(*),"
               " COALESCE(SUM(CASE WHEN last_seen_at >= ? THEN 1 ELSE 0 END), 0),"
               " COALESCE(SUM(CASE WHEN last_seen_at >= ? THEN 1 ELSE 0 END), 0),"
               " COALESCE(SUM(CASE WHEN last_seen_at >= ? THEN 1 ELSE 0 END), 0),"
               " COALESCE(SUM(CASE WHEN last_seen_at >= ? THEN 1 ELSE 0 END), 0),"
               " COALESCE(SUM(CASE WHEN created_at >= ? THEN 1 ELSE 0 END), 0),"
               " COALESCE(SUM(CASE WHEN blocked = 1 THEN 1 ELSE 0 END), 0) FROM users")
        with self.lock:
            row = self.execute(sql, (now - ONLINE_WINDOW, now - 86400, now - 7 * 86400, now - 30 * 86400, now - 86400)).fetchone()
        keys = ("total", "online", "day", "week", "month", "new_day", "blocked")
        return {k: int(v) for k, v in zip(keys, row)}

    def broadcast_recipients(self) -> list[int]:
        """Усі, кому можна розсилати: хто запускав бота й не заблокував його."""
        with self.lock:
            return [int(r[0]) for r in self.execute("SELECT user_id FROM users WHERE blocked=0 ORDER BY user_id").fetchall()]

    def mark_blocked(self, user_ids: list[int]) -> None:
        """Позначає тих, хто заблокував бота: наступні розсилки їх пропускають (до нового /start)."""
        if not user_ids:
            return
        with self.tx():
            for uid in user_ids:
                self.execute("UPDATE users SET blocked=1 WHERE user_id=?", (int(uid),))

    def ensure_user(self, user_id: int) -> None:
        with self.tx():
            self.execute(
                "INSERT OR IGNORE INTO users(user_id, spins_total, created_at) VALUES (?,?,?)",
                (user_id, DEFAULT_SPINS, int(time.time())))

    def find_user(self, ref: str) -> dict | None:
        ref = ref.strip()
        with self.lock:
            if ref.isdigit():
                return self._one(f"SELECT {_sel(USER_COLS)} FROM users WHERE user_id=?", (int(ref),), USER_COLS)
            return self._one(f"SELECT {_sel(USER_COLS)} FROM users WHERE lower(username)=lower(?)",
                             (ref.lstrip("@"),), USER_COLS)

    def get_user(self, user_id: int) -> dict | None:
        with self.lock:
            return self._one(f"SELECT {_sel(USER_COLS)} FROM users WHERE user_id=?", (user_id,), USER_COLS)

    def add_spins(self, user_id: int, delta: int) -> int:
        with self.tx():
            self.execute("UPDATE users SET spins_total = MAX(spins_used, spins_total + ?) WHERE user_id=?",
                         (delta, user_id))
        return self.attempts_left(user_id)

    def add_spins_all(self, delta: int) -> int:
        with self.tx():
            count = self.execute("SELECT COUNT(*) FROM users").fetchone()[0]
            self.execute("UPDATE users SET spins_total = MAX(spins_used, spins_total + ?)", (delta,))
            return count

    def apply_referral(self, invitee: int, inviter: int) -> bool:
        if invitee == inviter:
            return False
        with self.tx():
            inviter_row = self._one("SELECT referrals FROM users WHERE user_id=?", (inviter,), ("referrals",))
            invitee_row = self._one("SELECT referred_by FROM users WHERE user_id=?", (invitee,), ("referred_by",))
            if not inviter_row or not invitee_row or invitee_row["referred_by"] is not None:
                return False
            if inviter_row["referrals"] >= MAX_REFERRALS:
                return False
            self.execute("UPDATE users SET referred_by=? WHERE user_id=?", (inviter, invitee))
            self.execute("UPDATE users SET spins_total=spins_total+1, referrals=referrals+1 WHERE user_id=?",
                         (inviter,))
            return True

    def attempts_left(self, user_id: int) -> int:
        row = self.get_user(user_id)
        return max(0, row["spins_total"] - row["spins_used"]) if row else 0

    def get_active_promo(self, user_id: int) -> dict | None:
        with self.lock:
            return self._one(f"SELECT {_sel(PROMO_COLS)} FROM promos WHERE user_id=? AND expires_at>?",
                             (user_id, int(time.time())), PROMO_COLS)

    def spin(self, user_id: int, code: str) -> tuple[str, dict | None]:
        now = int(time.time())
        with self.tx():
            self.execute(
                "INSERT OR IGNORE INTO users(user_id, spins_total, created_at) VALUES (?,?,?)",
                (user_id, DEFAULT_SPINS, now))
            user = self._one("SELECT spins_total, spins_used FROM users WHERE user_id=?", (user_id,),
                             ("spins_total", "spins_used"))
            if user["spins_total"] - user["spins_used"] < 1:
                return "no_attempts", None
            self.execute("UPDATE users SET spins_used=spins_used+1 WHERE user_id=? AND spins_total-spins_used>=1",
                         (user_id,))
            if code == NO_PRIZE:
                # «Без виграшу»: спробу списано, запис у promos НЕ додається (а наявний бонус лишається чинним)
                return "ok", {"user_id": user_id, "code": code, "issued_at": now, "expires_at": None}
            self.execute(
                "INSERT OR REPLACE INTO promos(user_id, code, issued_at, expires_at, reminded) VALUES (?,?,?,?,0)",
                (user_id, code, now, now + PROMO_TTL))
            return "ok", {"user_id": user_id, "code": code, "issued_at": now, "expires_at": now + PROMO_TTL}

    def delete_promo(self, user_id: int, expires_at: int | None = None) -> bool:
        with self.tx():
            if expires_at is None:
                existed = self.execute("SELECT 1 FROM promos WHERE user_id=?", (user_id,)).fetchone()
                self.execute("DELETE FROM promos WHERE user_id=?", (user_id,))
            else:
                existed = self.execute("SELECT 1 FROM promos WHERE user_id=? AND expires_at=?",
                                       (user_id, expires_at)).fetchone()
                self.execute("DELETE FROM promos WHERE user_id=? AND expires_at=?", (user_id, expires_at))
            return existed is not None

    def mark_reminded(self, user_id: int) -> None:
        with self.tx():
            self.execute("UPDATE promos SET reminded=1 WHERE user_id=?", (user_id,))

    def list_promos(self) -> list[dict]:
        with self.lock:
            return self._all(f"SELECT {_sel(PROMO_COLS)} FROM promos", (), PROMO_COLS)

    def set_cart(self, user_id: int, count: int) -> None:
        with self.tx():
            if count > 0:
                self.execute("INSERT OR REPLACE INTO carts(user_id, item_count, updated_at) VALUES (?,?,?)",
                             (user_id, count, int(time.time())))
            else:
                self.execute("DELETE FROM carts WHERE user_id=?", (user_id,))

    def get_cart(self, user_id: int) -> dict | None:
        with self.lock:
            return self._one(f"SELECT {_sel(CART_COLS)} FROM carts WHERE user_id=?", (user_id,), CART_COLS)

    def list_carts(self) -> list[dict]:
        with self.lock:
            return self._all(f"SELECT {_sel(CART_COLS)} FROM carts", (), CART_COLS)

    def consume_order(self, user_id: int, payload: str, total: int, promo_code: str | None,
                      details: str = "", coupon: str | None = None) -> tuple[int, int]:
        """Зберігає замовлення. Якщо застосовано промокод адміна (coupon) — його використання списується тут же,
        в одній транзакції (перевірка ліміту + +1), а бонус Колеса НЕ видаляється (він не діяв у цьому замовленні).
        Без coupon — як раніше: бонус Колеса погашається. CouponUnavailable → транзакція відкочується, замовлення немає."""
        now = int(time.time())
        with self.tx():
            if coupon:
                row = self._one("SELECT used, max_uses, per_user FROM promo_codes WHERE code=?", (coupon,),
                                ("used", "max_uses", "per_user"))
                if not row:
                    raise CouponUnavailable("not_found")
                if row["max_uses"] is not None and row["used"] >= row["max_uses"]:
                    raise CouponUnavailable("exhausted")
                if row["per_user"] and self.execute("SELECT 1 FROM coupon_uses WHERE code=? AND user_id=?",
                                                    (coupon, user_id)).fetchone():
                    raise CouponUnavailable("used")                  # цей клієнт уже застосовував код
                self.execute("UPDATE promo_codes SET used = used + 1 WHERE code=?", (coupon,))
                self.execute("INSERT OR IGNORE INTO coupon_uses(code, user_id, used_at) VALUES (?,?,?)", (coupon, user_id, now))
            elif promo_code:
                # Бонус Колеса одноразовий: перевіряємо в ТІЙ САМІЙ транзакції, що він ще існує (захист від гонки
                # «два замовлення одночасно, обидва зі знижкою»), і лише тоді погашаємо.
                if not self.execute("SELECT 1 FROM promos WHERE user_id=? AND code=? AND expires_at>?",
                                    (user_id, promo_code, now)).fetchone():
                    raise PromoGone()
            self.execute(
                "INSERT INTO orders(user_id, created_at, total, promo_code, payload, details) VALUES (?,?,?,?,?,?)",
                (user_id, now, total, promo_code, payload, details or None))
            order_id = self.execute("SELECT last_insert_rowid()").fetchone()[0]
            if not coupon:
                self.execute("DELETE FROM promos WHERE user_id=?", (user_id,))
            self.execute("DELETE FROM carts WHERE user_id=?", (user_id,))
            return int(order_id), now

    def seed_products(self, items: list[dict]) -> int:
        with self.tx():
            if self.execute("SELECT COUNT(*) FROM products").fetchone()[0]:
                return 0
            for p in items:
                self.execute(
                    'INSERT INTO products(id, name, price, "desc", img, emoji, available) VALUES (?,?,?,?,?,?,1)',
                    (p["id"], p["name"], int(p["price"]), p.get("desc", ""), p.get("img", ""), p.get("emoji", "🛍")))
            return len(items)

    def list_products(self) -> list[dict]:
        with self.lock:
            return self._all(f"SELECT {_sel(PRODUCT_COLS)} FROM products ORDER BY pos, rowid", (), PRODUCT_COLS)

    def get_products_map(self) -> dict[str, dict]:
        return {p["id"]: p for p in self.list_products()}

    def get_product(self, product_id: str) -> dict | None:
        with self.lock:
            return self._one(f"SELECT {_sel(PRODUCT_COLS)} FROM products WHERE id=?", (product_id,), PRODUCT_COLS)

    def toggle_product(self, product_id: str) -> bool | None:
        with self.tx():
            row = self._one("SELECT available FROM products WHERE id=?", (product_id,), ("available",))
            if not row:
                return None
            new_value = 0 if row["available"] else 1
            self.execute("UPDATE products SET available=? WHERE id=?", (new_value, product_id))
            return bool(new_value)

    def set_price(self, product_id: str, price: int) -> bool:
        with self.tx():
            if not self.execute("SELECT 1 FROM products WHERE id=?", (product_id,)).fetchone():
                return False
            # звичайна зміна ціни = без знижки: стара ціна не повинна «зависнути» й показувати хибну знижку
            self.execute("UPDATE products SET price=?, old_price=NULL WHERE id=?", (int(price), product_id))
            return True

    def set_discount(self, product_id: str, new_price: int, old_price: int | None = None) -> tuple[str, dict | None]:
        """Знижка: нова ціна + стара (закреслена).  Повертає (статус, товар після змін).
        Статуси: ok | not_found | not_lower (стара ціна має бути вищою за нову).
        Стара ціна, якщо не передана: уже наявна old_price (якщо вона вища за нову), інакше поточна price."""
        with self.tx():
            row = self._one('SELECT "price", "old_price" FROM products WHERE id=?', (product_id,), ("price", "old_price"))
            if not row:
                return "not_found", None
            if old_price is None:
                current, existing = int(row["price"]), row["old_price"]
                old_price = int(existing) if existing and int(existing) > new_price else current
            if old_price <= new_price:
                return "not_lower", None
            self.execute("UPDATE products SET price=?, old_price=? WHERE id=?", (int(new_price), int(old_price), product_id))
        return "ok", self.get_product(product_id)

    def clear_discount(self, product_id: str, restore: bool = True) -> tuple[str, dict | None]:
        """Прибирає знижку. restore=True — повертає ціну до old_price; False — лишає поточну ціну, прибирає лише закреслення.
        Статуси: ok | not_found | no_discount."""
        with self.tx():
            row = self._one('SELECT "price", "old_price" FROM products WHERE id=?', (product_id,), ("price", "old_price"))
            if not row:
                return "not_found", None
            if not row["old_price"]:
                return "no_discount", None
            price = int(row["old_price"]) if restore and int(row["old_price"]) > int(row["price"]) else int(row["price"])
            self.execute("UPDATE products SET price=?, old_price=NULL WHERE id=?", (price, product_id))
        return "ok", self.get_product(product_id)

    # --- масові зміни цін ------------------------------------------------
    _BASE_PRICE = "CASE WHEN old_price IS NOT NULL AND old_price > price THEN old_price ELSE price END"

    def sale_all(self, percent: int) -> tuple[int, int]:
        """Знижка percent% на ВСІ товари одним запитом. Рахується від ПОЧАТКОВОЇ ціни (old_price, а якщо її нема — price),
        тому повторний запуск не «накопичує» знижку: /saleall 20, потім /saleall 30 дає −30% від початкової ціни.
        Округлення: цілі гривні, від .5 вгору (стабільно, без банківського округлення).
        Товари, у яких знижка не змінює ціну (дуже низька ціна), пропускаються. Повертає (оновлено, усього)."""
        new = f"(({self._BASE_PRICE}) * (100 - ?) + 50) / 100"
        cond = f"{new} < ({self._BASE_PRICE}) AND {new} >= 1"
        with self.tx():
            total = self.execute("SELECT COUNT(*) FROM products").fetchone()[0]
            count_sql = f"SELECT COUNT(*) FROM products WHERE {cond}"
            updated = self.execute(count_sql, (int(percent),) * count_sql.count("?")).fetchone()[0]
            update_sql = f"UPDATE products SET price = {new}, old_price = ({self._BASE_PRICE}) WHERE {cond}"
            self.execute(update_sql, (int(percent),) * update_sql.count("?"))
        return int(updated), int(total)

    def reset_prices(self) -> tuple[int, int]:
        """Скасовує всі знижки: price = old_price, old_price = NULL. Повертає (скинуто, усього товарів)."""
        with self.tx():
            total = self.execute("SELECT COUNT(*) FROM products").fetchone()[0]
            reset = self.execute("SELECT COUNT(*) FROM products WHERE old_price IS NOT NULL").fetchone()[0]
            self.execute("UPDATE products SET price = CASE WHEN old_price > price THEN old_price ELSE price END, "
                         "old_price = NULL WHERE old_price IS NOT NULL")
        return int(reset), int(total)

    # --- промокоди адміна -----------------------------------------------
    def get_coupon(self, code: str) -> dict | None:
        with self.lock:
            return self._one(f"SELECT {_sel(COUPON_COLS)} FROM promo_codes WHERE code=?", (code,), COUPON_COLS)

    def check_coupon(self, raw_code: object, user_id: int | None = None) -> tuple[str, dict | None]:
        """Єдина перевірка промокоду (і для Mini App, і для замовлення).
        Статуси: ok | empty | wheel | not_found | exhausted | used (клієнт уже застосовував цей код)."""
        code = normalize_code(raw_code)
        if not code:
            return "empty", None
        if code in WHEEL_CODES:
            return "wheel", None
        row = self.get_coupon(code)
        if not row:
            return "not_found", None
        if row["max_uses"] is not None and row["used"] >= row["max_uses"]:
            return "exhausted", row
        if user_id is not None and row["per_user"]:
            with self.lock:
                if self.execute("SELECT 1 FROM coupon_uses WHERE code=? AND user_id=?", (code, int(user_id))).fetchone():
                    return "used", row
        return "ok", row

    def list_coupons(self) -> list[dict]:
        with self.lock:
            return self._all(f"SELECT {_sel(COUPON_COLS)} FROM promo_codes ORDER BY created_at, code", (), COUPON_COLS)

    def add_coupon(self, code: str, kind: str, value: int, max_uses: int | None, per_user: bool = True) -> bool:
        with self.tx():
            if self.execute("SELECT 1 FROM promo_codes WHERE code=?", (code,)).fetchone():
                return False
            self.execute("DELETE FROM coupon_uses WHERE code=?", (code,))          # старі сліди видаленого коду
            self.execute("INSERT INTO promo_codes(code, kind, value, max_uses, used, created_at, per_user) "
                         "VALUES (?,?,?,?,0,?,?)", (code, kind, int(value), max_uses, int(time.time()), 1 if per_user else 0))
            return True

    def delete_coupon(self, code: str) -> dict | None:
        with self.tx():
            row = self._one(f"SELECT {_sel(COUPON_COLS)} FROM promo_codes WHERE code=?", (code,), COUPON_COLS)
            if row:
                self.execute("DELETE FROM promo_codes WHERE code=?", (code,))
                self.execute("DELETE FROM coupon_uses WHERE code=?", (code,))
            return row

    def get_order(self, order_id: int) -> dict | None:
        with self.lock:
            return self._one(f"SELECT {_sel(ORDER_COLS)} FROM orders WHERE id=?", (int(order_id),), ORDER_COLS)

    def set_ttn(self, order_id: int, ttn: str) -> None:
        with self.tx():
            self.execute("UPDATE orders SET ttn=? WHERE id=?", (ttn, int(order_id)))

    def user_has_ttn(self, user_id: int, ttn: str) -> bool:
        with self.lock:
            return self.execute("SELECT 1 FROM orders WHERE user_id=? AND ttn=? LIMIT 1",
                                (user_id, ttn)).fetchone() is not None

    def get_user_orders(self, user_id: int, limit: int = 20) -> list[dict]:
        with self.lock:
            return self._all(
                f"SELECT {_sel(ORDER_COLS)} FROM orders WHERE user_id=? ORDER BY created_at DESC, id DESC LIMIT ?",
                (user_id, int(limit)), ORDER_COLS)


async def dbrun(fn, *args):
    """Виконує метод БД в окремому потоці бази (fn — метод екземпляра Database)."""
    loop = asyncio.get_running_loop()
    return await loop.run_in_executor(fn.__self__.executor, fn, *args)


# ----------------------------------------------------------------------
# Таймери (asyncio.create_task): згорання промокоду та нагадування про кошик
# ----------------------------------------------------------------------
class Scheduler:
    def __init__(self, bot: Bot, db: Database) -> None:
        self.bot = bot
        self.db = db
        self.expiry: dict[int, asyncio.Task] = {}
        self.reminders: dict[int, asyncio.Task] = {}

    # --- 24 години: видалити промокод ------------------------------------
    def schedule_expiry(self, user_id: int, expires_at: int) -> None:
        old = self.expiry.pop(user_id, None)
        if old:
            old.cancel()
        self.expiry[user_id] = asyncio.create_task(self._expiry_worker(user_id, expires_at))

    async def _expiry_worker(self, user_id: int, expires_at: int) -> None:
        try:
            await asyncio.sleep(max(0, expires_at - time.time()))
            if await dbrun(self.db.delete_promo, user_id, expires_at):
                log.info("Промокод користувача %s згорів (24 год) і видалений з бази", user_id)
            self.cancel_reminder(user_id)
            await dbrun(self.db.set_cart, user_id, 0)
        except asyncio.CancelledError:
            raise
        except Exception:
            log.exception("Помилка таймера згорання для %s", user_id)
        finally:
            if self.expiry.get(user_id) is asyncio.current_task():
                self.expiry.pop(user_id, None)

    # --- 30 хвилин: нагадати про кошик -----------------------------------
    def schedule_reminder(self, user_id: int, delay: float = REMINDER_DELAY) -> None:
        self.cancel_reminder(user_id)
        self.reminders[user_id] = asyncio.create_task(self._reminder_worker(user_id, delay))

    def cancel_reminder(self, user_id: int) -> None:
        task = self.reminders.pop(user_id, None)
        if task and task is not asyncio.current_task():
            task.cancel()

    def cancel_all(self, user_id: int) -> None:
        self.cancel_reminder(user_id)
        task = self.expiry.pop(user_id, None)
        if task and task is not asyncio.current_task():
            task.cancel()

    async def _reminder_worker(self, user_id: int, delay: float) -> None:
        try:
            await asyncio.sleep(max(0, delay))
            promo = await dbrun(self.db.get_active_promo, user_id)
            cart = await dbrun(self.db.get_cart, user_id)
            # нагадуємо лише якщо: промокод ще діє, товари в кошику є і ми ще не нагадували
            if not promo or promo["reminded"] or not cart or cart["item_count"] < 1:
                return
            user = await dbrun(self.db.get_user, user_id)
            # Ім'я береться як є (у Telegram воно в називному відмінку; автоматично
            # відмінювати «Владислав» → «Владиславе» не вийде).
            name = esc(user["first_name"]) if user and user["first_name"] else "Друже"
            left = human_left(promo["expires_at"] - time.time())
            text = (
                f"{name}, ми помітили, що ви залишили товари у кошику. 🛍\n"
                f"Нагадуємо, що ваш промокод <b>{esc(promo['code'])}</b> діє ще <b>{left}</b>!\n\n"
                f"Щоб завершити замовлення, натисніть «{WEBAPP_BUTTON_TEXT}» внизу 👇"
            )
            # Кнопка — у reply-клавіатурі (з незмінним текстом), щоб sendData() спрацював після відкриття
            await self.bot.send_message(user_id, text, reply_markup=webapp_keyboard(user_id))
            await dbrun(self.db.mark_reminded, user_id)
            log.info("Надіслано нагадування про кошик користувачу %s", user_id)
        except asyncio.CancelledError:
            raise
        except TelegramForbiddenError:
            log.info("Користувач %s заблокував бота — нагадування пропущено", user_id)
        except TelegramAPIError:
            log.exception("Не вдалося надіслати нагадування користувачу %s", user_id)
        except Exception:
            log.exception("Помилка таймера нагадування для %s", user_id)
        finally:
            if self.reminders.get(user_id) is asyncio.current_task():
                self.reminders.pop(user_id, None)

    # --- після перезапуску бота відновлюємо таймери з бази ---------------
    async def restore(self) -> None:
        now = time.time()
        promos = await dbrun(self.db.list_promos)
        active = {}
        for p in promos:
            if p["expires_at"] <= now:
                await dbrun(self.db.delete_promo, p["user_id"], p["expires_at"])
                log.info("Прострочений промокод %s видалено при старті", p["user_id"])
            else:
                active[p["user_id"]] = p
                self.schedule_expiry(p["user_id"], p["expires_at"])
        for cart in await dbrun(self.db.list_carts):
            p = active.get(cart["user_id"])
            if p and not p["reminded"]:
                self.schedule_reminder(cart["user_id"], cart["updated_at"] + REMINDER_DELAY - now)
        log.info("Відновлено таймерів: промокодів %s", len(active))


# ----------------------------------------------------------------------
# Розрахунок замовлення (ті самі правила, що у фронтенді)
# ----------------------------------------------------------------------
def calculate(items: list[dict], promo: str | None, coupon: dict | None = None) -> dict:
    """promo — бонус Колеса; coupon — промокод адміна. Діє лише ОДИН: якщо є coupon, бонус Колеса ігнорується."""
    units = sorted((it["price"] for it in items for _ in range(it["qty"])), reverse=True)
    subtotal = sum(units)
    discount = 0
    if coupon:
        promo = None
        if coupon["kind"] == "percent":
            discount = (subtotal * int(coupon["value"]) + 50) // 100     # як у Колеса: округлення від .5 вгору
        else:
            discount = min(int(coupon["value"]), subtotal)               # фіксована сума, не більше суми замовлення
    elif promo == "VAD10":
        discount = (subtotal * 10 + 50) // 100              # −10% від суми, округлення вгору від .5
    elif promo == "VAD15":
        discount = (subtotal * 15 + 50) // 100              # −15% від суми, округлення вгору від .5
    elif promo == "3FOR2":                                  # АРХІВНИЙ приз: лише для вже виданих промокодів
        discount = sum(units[2::3])                         # кожна 3-тя (найдешевша в трійці) безкоштовна
    elif promo == "SECOND20" and len(units) >= 2:
        discount = (units[1] * 20 + 50) // 100              # −20% на другу за вартістю одиницю
    free_ship = promo == "FREESHIP600" and subtotal >= FREE_SHIP_FROM      # безкоштовна доставка від 600 ₴
    return {
        "subtotal": subtotal, "discount": discount,
        "free_ship": free_ship, "total": subtotal - discount, "units": len(units),
    }


def clean_text(value: object, limit: int = 100) -> str:
    return " ".join(str(value or "").split())[:limit]


class OutOfStockError(ValueError):
    """У замовленні є товар, якого немає в наявності (available = 0) або якого немає в каталозі."""

    def __init__(self, names: list[str]) -> None:
        super().__init__("out of stock: " + ", ".join(names))
        self.names = names


def extract_coupon(raw: str) -> str | None:
    """Код промокоду адміна з JSON замовлення (поле coupon) — нормалізований, або None."""
    try:
        data = json.loads(raw)
    except (TypeError, ValueError):
        return None
    return (normalize_code(data.get("coupon")) or None) if isinstance(data, dict) else None


def parse_order(raw: str, promo: str | None, products: dict[str, dict], coupon: dict | None = None) -> dict:
    """Перевіряє JSON з Mini App. Ціни та промокод беруться ЗІ СВОГО боку (каталог і база),
    значення з JSON використовуються лише як довідкові."""
    try:
        data = json.loads(raw)
    except json.JSONDecodeError as exc:
        raise ValueError("Некоректний JSON") from exc
    if not isinstance(data, dict):
        raise ValueError("Некоректна структура даних")

    customer = data.get("customer") or {}
    name = clean_text(customer.get("name"))
    phone = "".join(ch for ch in str(customer.get("phone", "")) if ch.isdigit() or ch == "+")[:16]
    city = clean_text(customer.get("city"))
    branch = "".join(ch for ch in str(customer.get("branch", "")) if ch.isdigit())[:5]
    if not (name and city and branch and sum(c.isdigit() for c in phone) >= 10):
        raise ValueError("Не всі дані клієнта заповнені")

    # Той самий товар у кількох рядках СКЛАДАЄМО в один і лише потім обмежуємо MAX_QTY (інакше ліміт обходився
    # дублікатами), а кількість різних позицій обмежена (довге замовлення не вміщається в повідомлення адміну).
    wanted: dict[str, int] = {}
    raw_items = data.get("items")
    for entry in (raw_items[:200] if isinstance(raw_items, list) else []):
        if not isinstance(entry, dict) or isinstance(entry.get("q"), bool):
            continue
        try:
            qty = int(entry.get("q", 0))
        except (TypeError, ValueError, OverflowError):       # OverflowError: JSON 1e999 → inf
            continue
        if qty < 1:
            continue
        pid = str(entry.get("id"))[:64]
        wanted[pid] = min(MAX_QTY, wanted.get(pid, 0) + qty)
    if len(wanted) > MAX_ORDER_LINES:
        raise ValueError("Забагато позицій у замовленні")
    items, unavailable = [], []
    for pid, qty in wanted.items():
        product = products.get(pid)                           # ціна й наявність — ЛИШЕ з бази
        if not product:
            unavailable.append("товар, якого вже немає в каталозі")
        elif not product["available"]:
            unavailable.append(product["name"])
        else:
            items.append({"name": product["name"], "price": product["price"], "qty": qty,
                          "sum": product["price"] * qty})
    if unavailable:                                             # замовлення блокується повністю
        raise OutOfStockError(list(dict.fromkeys(unavailable)))
    if not items:
        raise ValueError("Порожній кошик")

    payment = data.get("payment") if data.get("payment") in PAYMENTS else "cod"
    calc = calculate(items, promo, coupon)
    client_promo = str(data.get("promo") or "").upper() or None
    if coupon:
        promo = None                                            # бонус Колеса у цьому замовленні не діє
    return {
        "customer": {"name": name, "phone": phone, "city": city, "branch": branch},
        "items": items, "payment": payment, "promo": promo, "coupon": coupon, "client_promo": client_promo,
        "client_total": data.get("total"), "gift_choice": clean_text(data.get("gift_choice"), 80),
        **calc,
    }


def order_view(row: dict, products: dict | None = None) -> dict:
    """Замовлення з БД → зручний для Mini App / чату вигляд."""
    details = None
    if row.get("details"):
        try:
            details = json.loads(row["details"])
        except (TypeError, ValueError):
            details = None
    items, payment = [], "cod"
    if details:
        items = [{"name": str(i.get("name", "")), "qty": int(i.get("qty", 1)), "sum": int(i.get("sum", 0))}
                 for i in details.get("items", [])]
        payment = details.get("payment", "cod")
    else:  # старі замовлення без details: відновлюємо з вихідного JSON
        try:
            data = json.loads(row["payload"])
            for entry in data.get("items", []):
                product = (products or {}).get(str(entry.get("id")))
                qty = max(1, min(int(entry.get("q", 1)), MAX_QTY))
                if product:
                    items.append({"name": product["name"], "qty": qty, "sum": product["price"] * qty})
            payment = data.get("payment", "cod")
        except Exception:
            pass
    if payment not in PAYMENTS:
        payment = "cod"
    return {
        "id": row["id"], "no": order_number(row["id"], row["created_at"]), "ts": row["created_at"],
        "date": fmt_dt(row["created_at"]), "items": items, "total": row["total"], "promo": row["promo_code"],
        "payment": payment, "payment_label": PAYMENTS[payment], "payment_short": PAYMENT_SHORT[payment],
        "ttn": row.get("ttn") or None,
    }


# ----------------------------------------------------------------------
# Нова Пошта: відстеження посилки за ТТН (метод getStatusDocuments)
# ----------------------------------------------------------------------
NP_URL = "https://api.novaposhta.ua/v2.0/json/"
NP_CACHE_TTL = 60                      # секунд: не смикаємо API Нової Пошти частіше за раз на хвилину на ТТН
_np_cache: dict[str, tuple[float, dict]] = {}

# Код статусу Нової Пошти -> (емодзі, зрозумілий текст). Невідомий код — показуємо текст самої Нової Пошти.
NP_STATUS = {
    "1":   ("🕐", "Очікує надходження від відправника"),
    "3":   ("❓", "ТТН ще не з’явилась у системі Нової Пошти"),
    "4":   ("🚚", "Відправлення в дорозі"),
    "41":  ("🚚", "Відправлення в дорозі"),
    "5":   ("🚚", "Прямує до міста одержувача"),
    "6":   ("🚚", "Доставляється у відділення"),
    "7":   ("📬", "Прибуло у відділення"),
    "8":   ("📬", "Прибуло в поштомат"),
    "9":   ("✅", "Отримано"),
    "10":  ("✅", "Отримано"),
    "11":  ("✅", "Отримано"),
    "12":  ("📦", "Комплектується до відправлення"),
    "101": ("🚚", "Прямує до одержувача"),
    "102": ("↩️", "Відмова від отримання — створено повернення"),
    "103": ("↩️", "Відмова одержувача"),
}
NP_RECEIVED = {"9", "10", "11"}


def _np_date(value: object) -> str:
    """'30-12-2026 15:20:00' або '2026-12-30 15:20:00' -> '30.12.2026'."""
    text = str(value or "")
    m = re.match(r"(\d{2})[-.](\d{2})[-.](\d{4})", text)
    if m:
        return f"{m.group(1)}.{m.group(2)}.{m.group(3)}"
    m = re.match(r"(\d{4})-(\d{2})-(\d{2})", text)
    return f"{m.group(3)}.{m.group(2)}.{m.group(1)}" if m else ""


def parse_np_response(data: object) -> dict:
    """Розбирає відповідь getStatusDocuments у короткий словник для Mini App."""
    if not isinstance(data, dict) or not data.get("success"):
        return {"ok": False, "error": "np_error"}
    rows = data.get("data") or []
    info = rows[0] if rows and isinstance(rows[0], dict) else None
    if not info:
        return {"ok": False, "error": "np_error"}
    code = str(info.get("StatusCode", "")).strip()
    np_text = str(info.get("Status", "")).strip()
    emoji, status = NP_STATUS.get(code, ("📦", np_text or "Статус уточнюється"))
    received = code in NP_RECEIVED
    date = _np_date(info.get("RecipientDateTime")) if received else ""
    date = date or _np_date(info.get("ScheduledDeliveryDate"))
    return {
        "ok": True, "number": str(info.get("Number", "")), "code": code, "emoji": emoji,
        "status": status, "np_status": np_text, "received": received,
        "city": str(info.get("CityRecipient", "") or "").strip(),
        "warehouse": str(info.get("WarehouseRecipient", "") or "").strip(),
        "delivery_date": date,
    }


async def np_track(ttn: str) -> dict:
    """Запитує статус посилки в Нової Пошти. Результат кешується на хвилину."""
    now = time.time()
    cached = _np_cache.get(ttn)
    if cached and now - cached[0] < NP_CACHE_TTL:
        return cached[1]
    payload = {
        "apiKey": NP_API_KEY,
        "modelName": "TrackingDocument",
        "calledMethod": "getStatusDocuments",
        "methodProperties": {"Documents": [{"DocumentNumber": ttn, "Phone": ""}]},
    }
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=10)) as session:
            async with session.post(NP_URL, json=payload) as resp:
                data = await resp.json(content_type=None)
    except Exception as exc:
        log.warning("Нова Пошта недоступна (ТТН %s): %s", ttn, exc)
        return {"ok": False, "error": "np_unavailable"}
    result = parse_np_response(data)
    if result["ok"]:
        if len(_np_cache) > 500:
            _np_cache.clear()
        _np_cache[ttn] = (now, result)
    else:
        log.warning("Нова Пошта повернула помилку для ТТН %s: %s", ttn, str(data)[:300])
    return result


TTN_RE = re.compile(r"[0-9]{10,14}")        # [0-9], а не \d: \d у Python приймає й «арабські» цифри


def parse_order_ref(ref: str) -> int | None:
    """'VD-1310-5' або '5' -> 5 (id замовлення)."""
    m = re.fullmatch(r"(?:VD-\d{4}-)?(\d{1,9})", ref.strip(), flags=re.IGNORECASE)
    return int(m.group(1)) if m else None


def promo_notes(order: dict) -> list[str]:
    promo = order["promo"]
    notes = []
    if promo == "3FOR2":
        notes.append(f"✨ Акція 1+1=3: безкоштовним зараховано найдешевший товар у кожній трійці (−{money(order['discount'])}).")
        if order["units"] < 3:
            notes.append("ℹ️ Акція не спрацювала: у замовленні менше трьох товарів.")
    elif promo == "SECOND20" and order["units"] < 2:
        notes.append("ℹ️ SECOND20 не спрацював: у замовленні лише один товар.")
    elif promo == "FREESHIP600":
        if order["free_ship"]:
            notes.append("🚚 FREESHIP600: безкоштовна доставка — відправлення Новою Поштою оплачуєте ви.")
        else:
            notes.append(f"ℹ️ FREESHIP600 не спрацював: сума товарів менша за {money(FREE_SHIP_FROM)}. Доставку оплачує клієнт.")
    elif promo == "WESTWOOD":
        wish = f" Побажання клієнта: <i>{esc(order['gift_choice'])}</i>" if order["gift_choice"] else " Побажань клієнт не вказав."
        notes.append(f"💎 Покладіть у посилку подарунковий кулон Vivienne Westwood.{wish}")
    if order["client_promo"] != promo:
        notes.append(f"⚠️ У Mini App клієнт бачив промокод <b>{esc(order['client_promo'] or 'немає')}</b>, "
                     f"а в базі зараз: <b>{esc(promo or 'немає')}</b> (міг згоріти). Сума розрахована за базою.")
    if isinstance(order["client_total"], (int, float)) and order["client_total"] != order["total"]:
        notes.append(f"⚠️ Сума в Mini App ({money(int(order['client_total']))}) відрізняється від розрахованої.")
    return notes


def admin_text(order: dict, order_no: str, message: Message) -> str:
    user = message.from_user
    c = order["customer"]
    username = f"@{esc(user.username)}" if user.username else "—"
    lines = [
        f"🛍 <b>Нове замовлення {order_no}</b>",
        "",
        "👤 <b>Клієнт</b>",
        f"ПІБ: {esc(c['name'])}",
        f"Телефон: <code>{esc(c['phone'])}</code>",
        f"Нова Пошта: {esc(c['city'])}, відділення №{esc(c['branch'])}",
        f'Telegram: <a href="tg://user?id={user.id}">{esc(user.full_name)}</a> ({username}), ID <code>{user.id}</code>',
        "",
        f"💳 <b>Оплата:</b> {PAYMENTS[order['payment']]}",
        "",
        "📦 <b>Товари</b>",
    ]
    for i, it in enumerate(order["items"], 1):
        lines.append(f"{i}. {esc(it['name'])} × {it['qty']} — {money(it['sum'])}")
    lines += ["", f"Товари: {money(order['subtotal'])}"]
    if order["discount"]:
        lines.append(f"Знижка: −{money(order['discount'])}")
    lines.append(f"<b>Разом до сплати: {money(order['total'])}</b> (без вартості доставки)")
    if order["payment"] == "cod":
        pre = min(PREPAYMENT, order["total"])
        lines.append(f"Передплата: {money(pre)} (очікується), при отриманні: {money(order['total'] - pre)}")
        lines.append("📩 <b>Надішліть клієнту реквізити</b> для передплати.")
    else:
        lines.append("📩 <b>Надішліть клієнту реквізити</b> для повної оплати.")
    if order.get("coupon"):
        lines += ["", f"🎟 Промокод адміна: <b>{esc(order['coupon']['code'])}</b> ({coupon_label(order['coupon'])}, "
                      f"−{money(order['discount'])})"]
    elif order["promo"]:
        lines += ["", f"🎟 Промокод клієнта: <b>{order['promo']}</b> ({esc(prize_title(order['promo']))})"]
    else:
        lines += ["", "🎟 Промокод: немає"]
    notes = promo_notes(order)
    if notes:
        lines += [""] + notes
    return "\n".join(lines)


def client_text(order: dict, order_no: str) -> str:
    c = order["customer"]
    total = order["total"]
    text = (
        f"✅ <b>Дякуємо за замовлення {order_no}!</b>\n\n"
        f"Сума замовлення: <b>{money(total)}</b>\n"
        f"Доставка: {esc(c['city'])}, відділення Нової Пошти №{esc(c['branch'])} — "
        f"{'безкоштовна 🚚' if order['free_ship'] else 'за тарифом Нової Пошти'}\n"
        f"Оплата: {PAYMENTS[order['payment']]}\n"
    )
    if order["payment"] == "iban":
        text += (
            f"\n💳 <b>Повна сума до сплати: {money(total)}</b>\n"
            "Реквізити для оплати надішле менеджер.\n"
        )
    else:
        pre = min(PREPAYMENT, total)
        text += (
            f"\n💳 Для відправлення потрібна <b>передплата {money(pre)}</b>. Реквізити для неї надішле менеджер.\n"
            f"Решту суми — <b>{money(total - pre)}</b> — сплатите при отриманні у відділенні Нової Пошти.\n"
        )
    if order.get("coupon"):
        text += f"\n🎟 Промокод <b>{esc(order['coupon']['code'])}</b> застосовано: −{money(order['discount'])}\n"
    if order["promo"] == "WESTWOOD":
        text += "\n💎 Подарунковий кулон Vivienne Westwood вже чекає вас у посилці!\n"
    return text + "\nМенеджер зв'яжеться з вами найближчим часом. 💜"


# ----------------------------------------------------------------------
# Реферали
# ----------------------------------------------------------------------
def parse_ref(payload: str | None) -> int | None:
    """Приймає 'ref_123456', 'ref=123456' або просто '123456'."""
    if not payload:
        return None
    m = re.fullmatch(r"(?:ref[_=-]?)?(\d{4,15})", payload.strip())
    return int(m.group(1)) if m else None


# ----------------------------------------------------------------------
# Обробники повідомлень
# ----------------------------------------------------------------------
@router.message(CommandStart())
async def cmd_start(message: Message, command: CommandObject, bot: Bot, db: Database) -> None:
    user = message.from_user
    is_new = await dbrun(db.upsert_user, user.id, user.first_name or "", user.username)

    # Реферальний хвіст: t.me/<бот>?start=ref_123456
    ref = parse_ref(command.args)
    if is_new and ref:
        if await dbrun(db.apply_referral, user.id, ref):
            log.info("Реферал: %s запросив %s", ref, user.id)
            try:
                await bot.send_message(
                    ref, f"🎉 Ваш друг <b>{esc(user.first_name)}</b> приєднався до vadrine!\n"
                         "Вам нараховано <b>+1 спробу</b> колеса фортуни.")
            except TelegramAPIError:
                log.warning("Не вдалося повідомити запросившого %s", ref)

    left = await dbrun(db.attempts_left, user.id)
    await message.answer(
        f"Привіт, <b>{esc(user.first_name)}</b>! 👋\n\n"
        "Ласкаво просимо до <b>vadrine</b> — аксесуари з характером.\n"
        f"Спроб на колесо фортуни: <b>{left}</b> 🎁\n\n"
        "Натисніть кнопку внизу, щоб відкрити магазин.\n"
        "Запросити друга і отримати ще спробу: /invite",
        reply_markup=webapp_keyboard(user.id),
    )


@router.message(Command("invite"))
async def cmd_invite(message: Message, bot: Bot) -> None:
    me = await bot.me()
    link = f"https://t.me/{me.username}?start=ref_{message.from_user.id}"
    await message.answer(
        "🎁 <b>Запросіть друга</b> — коли він відкриє бота вперше, ви отримаєте +1 спробу колеса.\n\n"
        f"Ваше посилання:\n{link}")


# ----------------------------------------------------------------------
# /help — список команд. Єдине джерело правди: з цих таблиць будується і текст довідки, і меню команд Telegram.
# Додаєте нову команду в бота — додайте рядок сюди (формат: ("/команда параметри", "короткий опис")).
# ----------------------------------------------------------------------
USER_HELP = [
    ("Магазин", [
        ("/start", "відкрити магазин і побачити, скільки спроб колеса лишилось"),
        ("/myorders", "мої останні замовлення та статус посилки"),
    ]),
    ("Бонуси", [
        ("/invite", "посилання для друга: +1 спроба колеса, коли він вперше відкриє бота"),
    ]),
    ("Довідка", [
        ("/help", "цей список команд (також /commands)"),
    ]),
]

ADMIN_HELP = [
    ("📦 Замовлення", [
        ("/setttn номер ТТН", "зберегти ТТН замовлення й сповістити клієнта"),
    ]),
    ("🛍 Каталог", [
        ("/products", "список товарів з id, цінами та наявністю"),
        ("/addproduct", "додати товар покроково, з фото (або в один рядок: id | ціна | назва | опис)"),
        ("/editproduct id", "змінити назву, ціну, опис чи фото товару"),
        ("/cancel", "скасувати поточний діалог (товар, розсилка)"),
        ("/toggleproduct id", "змінити наявність (є / немає)"),
        ("/moveproduct id позиція", "перемістити товар (число, up, down, top, bottom)"),
        ("/setimg id посилання", "змінити фото товару (кілька — через кому)"),
        ("/delproduct id", "видалити товар"),
    ]),
    ("💰 Ціни та знижки", [
        ("/setprice id ціна", "змінити ціну (діючу знижку скидає)"),
        ("/setdiscount id нова_ціна [стара]", "знижка на товар: закреслена стара ціна й відсоток"),
        ("/cleardiscount id [keep]", "прибрати знижку (keep — лишити поточну ціну)"),
        ("/saleall відсоток", "знижка на ВЕСЬ каталог, від 1 до 90 (або off)"),
        ("/resetprices", "скасувати всі знижки, повернути початкові ціни"),
    ]),
    ("🎟 Промокоди", [
        ("/addpromo КОД ЗНИЖКА [ліміт] [multi]", "створити промокод: 10%, 150₴; за замовчуванням 1 раз на клієнта"),
        ("/promos", "список промокодів і скільки разів їх використано"),
        ("/delpromo КОД", "видалити промокод"),
    ]),
    ("🎡 Колесо та користувачі", [
        ("/give id або @username [кількість]", "видати спроби колеса (мінус — забрати)"),
        ("/giveall кількість", "акція: додати спроби всім користувачам"),
        ("/spins id або @username", "стан користувача: спроби, промокод, реферали"),
    ]),
    ("📊 Статистика", [
        ("/stats", "активність: онлайн зараз, за 24 год / 7 / 30 днів, усього користувачів"),
    ]),
    ("📣 Розсилка", [
        ("/broadcast", "розсилка всім користувачам: текст, фото або альбом з підписом (спершу прев'ю)"),
        ("/stopbroadcast", "зупинити розсилку, що триває"),
    ]),
    ("🗄 Сервіс", [
        ("/backup", "надіслати свіжу копію бази vadrine.db"),
    ]),
]


def _help_usage(usage: str) -> str:
    """Команди з параметрами — у <code> (копіюються тапом); без параметрів — звичайним текстом (клікабельні в Telegram)."""
    return f"<code>{esc(usage)}</code>" if " " in usage else esc(usage)


def render_help(title: str, groups: list, footer: str = "") -> str:
    lines = [title]
    for name, items in groups:
        lines += ["", f"<b>{esc(name)}</b>"]
        lines += [f"{_help_usage(usage)} — {esc(desc)}" for usage, desc in items]
    if footer:
        lines += ["", footer]
    return "\n".join(lines)


def help_texts(is_admin: bool) -> list[str]:
    """Тексти довідки: користувачам — лише користувацькі команди; адміну — додатково блок адмінських."""
    user = render_help("📖 <b>Команди бота vadrine</b>", USER_HELP,
                       "🎡 Колесо Фортуни, гра, кошик і відстеження посилок — у магазині (кнопка внизу).")
    if not is_admin:
        return [user]
    admin = render_help("🔧 <b>Команди адміністратора</b>", ADMIN_HELP,
                        "ℹ️ Більшість команд, надісланих без параметрів, показують докладну інструкцію.")
    combined = user + "\n\n" + admin
    return [combined] if len(combined) <= 3900 else [user, admin]      # ліміт Telegram — 4096 символів


@router.message(Command("help", "commands"))
async def cmd_help(message: Message) -> None:
    for text in help_texts(message.from_user.id == ADMIN_ID):
        await message.answer(text)


async def setup_command_menu(bot: Bot) -> None:
    """Меню «/» у Telegram: усім — користувацькі команди, адміну (його чат) — ще й адмінські.
    Помилка (напр. ADMIN_ID не задано) не зупиняє бота. Не потрібно? Просто приберіть виклик у main()."""
    def to_menu(groups: list) -> list[BotCommand]:
        return [BotCommand(command=usage.split()[0].lstrip("/"), description=desc[:250])
                for _, items in groups for usage, desc in items]
    try:
        await bot.set_my_commands(to_menu(USER_HELP), scope=BotCommandScopeDefault())
        await bot.set_my_commands(to_menu(USER_HELP) + to_menu(ADMIN_HELP), scope=BotCommandScopeChat(chat_id=ADMIN_ID))
    except TelegramAPIError as exc:
        log.warning("Не вдалося встановити меню команд: %s", exc)


@router.message(Command("give"), F.from_user.id == ADMIN_ID)
async def cmd_give(message: Message, command: CommandObject, bot: Bot, db: Database) -> None:
    """Адмін видає прокрути:  /give <ID або @username> [кількість]   (за замовчуванням 1; мінус — забрати)."""
    parts = (command.args or "").split()
    if not parts:
        await message.answer(
            "🎁 <b>Видати прокрути</b>\n\n"
            "<code>/give 123456789</code> — +1 спроба\n"
            "<code>/give @username 3</code> — +3 спроби\n"
            "<code>/give 123456789 -1</code> — забрати одну\n\n"
            "Перевірити людину: <code>/spins @username</code>\n"
            "Користувач має хоча б раз натиснути /start у боті.")
        return
    try:
        amount = int(parts[1]) if len(parts) > 1 else 1
    except ValueError:
        await message.answer("Кількість має бути числом, напр. <code>/give @username 3</code>")
        return
    if amount == 0 or abs(amount) > 50:
        await message.answer("Вкажіть кількість від 1 до 50 (або від −1 до −50).")
        return
    target = await dbrun(db.find_user, parts[0])
    if not target:
        await message.answer("Користувача не знайдено. Він має хоча б раз натиснути /start у боті.")
        return

    left = await dbrun(db.add_spins, target["user_id"], amount)
    who = f"{esc(target['first_name'] or '—')} (ID <code>{target['user_id']}</code>)"
    report = f"✅ {who}: {amount:+d} {plural(abs(amount), 'спроба', 'спроби', 'спроб')}. Тепер доступно: <b>{left}</b>."
    if amount > 0:
        try:
            await bot.send_message(
                target["user_id"],
                f"🎁 Вам нараховано <b>+{amount}</b> {plural(amount, 'спробу', 'спроби', 'спроб')} колеса фортуни!\n"
                "Відкрийте магазин кнопкою внизу й крутіть.",
                reply_markup=webapp_keyboard(target["user_id"]))
        except TelegramAPIError:
            report += "\n⚠️ Повідомити користувача не вдалося (можливо, він заблокував бота), але спроби нараховано."
    await message.answer(report)


@router.message(Command("myorders"))
async def cmd_myorders(message: Message, db: Database) -> None:
    """Користувач дивиться свої останні замовлення прямо в чаті."""
    rows = await dbrun(db.get_user_orders, message.from_user.id, 5)
    products = await dbrun(db.get_products_map)
    if not rows:
        await message.answer("🧾 У вас поки немає замовлень.\nВідкрийте магазин кнопкою внизу — і оформіть перше!")
        return
    blocks = []
    for row in rows:
        o = order_view(row, products)
        items = "\n".join(f"• {esc(i['name'])} × {i['qty']}" for i in o["items"]) or "• —"
        promo = f"\n🎟 {esc(o['promo'])}" if o["promo"] else ""
        ttn = f"\n📦 ТТН: <code>{esc(o['ttn'])}</code>" if o.get("ttn") else ""
        blocks.append(f"<b>{o['no']}</b> · {o['date']}\n{items}{promo}{ttn}\n"
                      f"Разом: <b>{money(o['total'])}</b> · {esc(o['payment_short'])}")
    await message.answer("🧾 <b>Ваші останні замовлення</b>\n\n" + "\n\n".join(blocks))


@router.message(Command("setttn"), F.from_user.id == ADMIN_ID)
async def cmd_setttn(message: Message, command: CommandObject, bot: Bot, db: Database) -> None:
    """Адмін зберігає ТТН і клієнт одразу отримує сповіщення:  /setttn <номер замовлення або id> <ТТН>"""
    parts = (command.args or "").split()
    if len(parts) != 2:
        await message.answer(
            "📦 <b>Додати ТТН до замовлення</b>\n\n"
            "<code>/setttn VD-1310-5 20450123456789</code>\n"
            "<code>/setttn 5 20450123456789</code>\n\n"
            "Номер замовлення (VD-…) є в повідомленні про замовлення. "
            "Клієнт отримає сповіщення і побачить ТТН та статус у «Мої замовлення».")
        return
    order_id = parse_order_ref(parts[0])
    ttn = re.sub(r"\s+", "", parts[1])
    if order_id is None:
        await message.answer("Не розумію номер замовлення. Приклад: <code>VD-1310-5</code> або <code>5</code>")
        return
    if not TTN_RE.fullmatch(ttn):
        await message.answer("ТТН має містити від 10 до 14 цифр, без літер і пробілів.")
        return
    order = await dbrun(db.get_order, order_id)
    if not order:
        await message.answer("Замовлення з таким номером не знайдено.")
        return
    no = order_number(order["id"], order["created_at"])
    if order["ttn"] == ttn:
        await message.answer(f"ℹ️ Для {no} ця ТТН уже збережена, клієнта повторно не сповіщаю.")
        return

    changed = bool(order["ttn"])
    await dbrun(db.set_ttn, order_id, ttn)
    report = f"✅ ТТН <code>{ttn}</code> збережено для {no}."
    try:
        head = "📦 <b>ТТН вашого замовлення оновлено!</b>" if changed else "📦 <b>Ваше замовлення відправлено!</b>"
        await bot.send_message(
            order["user_id"],
            f"{head}\nТТН: <code>{ttn}</code>\n"
            "Відстежуйте статус у розділі «Мої замовлення»: відкрийте магазин кнопкою внизу "
            "й натисніть іконку чека.",
            reply_markup=webapp_keyboard(order["user_id"]))
        report += "\nКлієнту надіслано сповіщення."
    except TelegramAPIError:
        report += "\n⚠️ Сповістити клієнта не вдалося (можливо, він заблокував бота), але ТТН збережено."
    await message.answer(report)


def discount_pct(p: dict) -> int:
    """Відсоток знижки (0, якщо знижки немає або вона некоректна)."""
    old = p.get("old_price")
    if not old or int(old) <= int(p["price"]):
        return 0
    return round((int(old) - int(p["price"])) * 100 / int(old))


def price_text(p: dict) -> str:
    if p.get("old_price") and int(p["old_price"]) > int(p["price"]):
        return f"{money(p['price'])} <s>{money(p['old_price'])}</s> (−{discount_pct(p)}%)"
    return money(p["price"])


def product_line(p: dict) -> str:
    mark = "✅" if p["available"] else "❌"
    return f"{mark} <code>{esc(p['id'])}</code> — {esc(p['name'])} — {price_text(p)}"


@router.message(Command("products"), F.from_user.id == ADMIN_ID)
async def cmd_products(message: Message, db: Database) -> None:
    """Адмін бачить каталог з id товарів (вони потрібні для наступних команд)."""
    items = await dbrun(db.list_products)
    if not items:
        await message.answer("Каталог порожній. Додайте товар: /addproduct")
        return
    chunks, current = [], "🛍 <b>Каталог</b>\n"
    for p in items:                                      # ліміт Telegram — 4096 символів на повідомлення
        line = f"{items.index(p) + 1}. " + product_line(p) + "\n"
        if len(current) + len(line) > 3500:
            chunks.append(current)
            current = ""
        current += line
    chunks.append(current + "\n"
                  "✅ є в наявності · ❌ немає\n"
                  "<code>/addproduct</code> — додати товар (діалог)\n"
                  "<code>/editproduct id</code> — редагувати товар\n"
                  "<code>/toggleproduct id</code> — змінити наявність\n"
                  "<code>/setprice id ціна</code> — змінити ціну (знижка скидається)\n"
                  "<code>/setdiscount id нова_ціна [стара_ціна]</code> — зробити знижку\n"
                  "<code>/cleardiscount id [keep]</code> — прибрати знижку\n"
                  "<code>/saleall відсоток</code> — знижка на ВЕСЬ каталог, <code>/resetprices</code> — скасувати\n"
                  "🎟 Промокоди: /promos · /addpromo · /delpromo\n"
                  "<code>/setimg id посилання</code> — змінити фото\n"
                  "<code>/moveproduct id позиція</code> — перемістити в списку\n"
                  "<code>/delproduct id</code> — видалити товар")
    for chunk in chunks:
        await message.answer(chunk)


MAX_IMAGES = 10          # скільки фото може мати товар
MAX_IMG_FIELD = 2000     # максимальна довжина поля img у базі


def parse_images(text: str) -> list[str] | None:
    """'url1, url2  url3' -> ['url1', 'url2', 'url3'] (без дублікатів). None — якщо посилань нема, їх забагато
    або хоч одне некоректне (має бути https://… або images/…)."""
    urls = list(dict.fromkeys(u for u in re.split(r"[,\s]+", (text or "").strip()) if u))
    if not urls or len(urls) > MAX_IMAGES or len(",".join(urls)) > MAX_IMG_FIELD:
        return None
    return urls if all(re.fullmatch(r"(https://\S+|images/\S+)", u) for u in urls) else None


ADDPRODUCT_USAGE = (
    "➕ <b>Додати товар</b>\n\n"
    "Покроково (з фото): просто <code>/addproduct</code> без параметрів.\n\n"
    "Швидко, в один рядок:\n"
    "<code>/addproduct id | ціна | назва | опис | емодзі | фото</code>\n"
    "Обов'язкові лише перші три поля. Приклад:\n"
    "<code>/addproduct ring1 | 599 | Vivienne Westwood Ring | Каблучка з орбом | 💍</code>\n\n"
    "• <b>id</b> — латиницею, цифри та _ (2–32 символи), має бути унікальним\n"
    "• <b>фото</b> за замовчуванням <code>images/id.jpg</code>: просто завантажте файл у папку images "
    "репозиторію. Інші посилання (https://… або images/…) вкажіть шостим полем: кілька фото — через кому, «-» — без фото\n"
    "• розділяйте поля символом | ; сам символ | у тексті використовувати не можна")


@router.message(Command("addproduct"), F.from_user.id == ADMIN_ID)
async def cmd_addproduct(message: Message, command: CommandObject, db: Database, state: FSMContext = None) -> None:
    """/addproduct — покроковий діалог (FSM).  /addproduct id | ціна | назва | опис | емодзі | фото — швидкий запис в один рядок."""
    if not command.args and state is not None:
        await start_add_dialog(message, state)
        return
    fields = [f.strip() for f in (command.args or "").split("|")]
    if not command.args or not 3 <= len(fields) <= 6:
        await message.answer(ADDPRODUCT_USAGE)
        return
    pid = fields[0].lower()
    price_text = fields[1].replace(" ", "")
    name, desc = fields[2], (fields[3] if len(fields) > 3 else "")
    emoji = (fields[4] if len(fields) > 4 and fields[4] else "🛍")
    img = fields[5] if len(fields) > 5 and fields[5] else f"images/{pid}.jpg"
    if img == "-":
        img = ""
    problems = []
    if not re.fullmatch(r"[a-z0-9_]{2,32}", pid):
        problems.append("id: лише латиниця, цифри та _ (2–32 символи)")
    if not re.fullmatch(r"\d{1,7}", price_text) or int(price_text) < 1:
        problems.append("ціна: ціле число більше нуля")
    if not name or len(name) > 120:
        problems.append("назва: від 1 до 120 символів")
    if len(desc) > 200:
        problems.append("опис: до 200 символів")
    if len(emoji) > 12:
        problems.append("емодзі: вкажіть один значок")
    if img:
        urls = parse_images(img)
        if urls is None:
            problems.append(f"фото: https://… або images/файл.jpg, до {MAX_IMAGES} через кому (або «-» без фото)")
        else:
            img = ",".join(urls)
    if problems:
        await message.answer("😕 Товар не додано:\n• " + "\n• ".join(problems) + "\n\nПриклад: /addproduct")
        return
    product = {"id": pid, "name": name, "price": int(price_text), "desc": desc, "emoji": emoji, "img": img}
    if not await dbrun(db.add_product, product):
        await message.answer(f"Товар з id <code>{esc(pid)}</code> уже існує. "
                             "Змінити ціну — /setprice, наявність — /toggleproduct, фото — /setimg.")
        return
    photo = (f"\nФото: <code>{esc(img)}</code> — переконайтесь, що файл є в репозиторії." if img
             else "\nБез фото (на картці буде емодзі).")
    await message.answer(f"✅ Товар додано: <b>{esc(name)}</b> — {money(int(price_text))}\n"
                         f"id: <code>{esc(pid)}</code>{photo}\n"
                         "У магазині з'явиться за хвилину (або після повторного відкриття).")


MOVE_USAGE = (
    "↕️ <b>Порядок товарів</b>\n\n"
    "<code>/moveproduct id 1</code> — на 1-ше місце\n"
    "<code>/moveproduct id 5</code> — на 5-те місце\n"
    "<code>/moveproduct id up</code> або <code>down</code> — на одну позицію вгору чи вниз\n"
    "<code>/moveproduct id top</code> або <code>bottom</code> — на початок чи в кінець\n\n"
    "Номери позицій і id — у списку /products. Так само товари йдуть і в магазині.")


@router.message(Command("moveproduct"), F.from_user.id == ADMIN_ID)
async def cmd_moveproduct(message: Message, command: CommandObject, db: Database) -> None:
    """Змінює місце товару в каталозі:  /moveproduct <id> <позиція | top | bottom | up | down>"""
    parts = (command.args or "").split()
    target = parts[1].lower() if len(parts) == 2 else ""
    if len(parts) != 2 or not (target in ("top", "bottom", "up", "down") or re.fullmatch(r"\d{1,4}", target)) \
            or (target.isdigit() and int(target) < 1):
        await message.answer(MOVE_USAGE)
        return
    result = await dbrun(db.move_product, parts[0], target if not target.isdigit() else int(target))
    if result is None:
        await message.answer("Товар не знайдено. Список id: /products")
        return
    product = await dbrun(db.get_product, parts[0])
    await message.answer(f"✅ <b>{esc(product['name'])}</b> тепер на позиції {result[0]} із {result[1]}.\n"
                         "У магазині порядок зміниться за хвилину (або після повторного відкриття).")


@router.message(Command("delproduct"), F.from_user.id == ADMIN_ID)
async def cmd_delproduct(message: Message, command: CommandObject, db: Database) -> None:
    """Видаляє товар назавжди (з підтвердженням):  /delproduct <id>  →  /delproduct <id> так"""
    parts = (command.args or "").split()
    if not parts or len(parts) > 2:
        await message.answer("Використання: <code>/delproduct id</code>\nСписок id: /products\n"
                             "Щоб лише тимчасово сховати товар — /toggleproduct id.")
        return
    product = await dbrun(db.get_product, parts[0])
    if not product:
        await message.answer("Товар не знайдено. Список id: /products")
        return
    if len(parts) == 1 or parts[1].lower() not in ("так", "yes", "confirm"):
        await message.answer(
            f"⚠️ Видалити <b>{esc(product['name'])}</b> (<code>{esc(product['id'])}</code>) назавжди?\n"
            "Товар зникне з каталогу та з кошиків; історія замовлень збережеться.\n\n"
            f"Підтвердьте: <code>/delproduct {esc(product['id'])} так</code>\n"
            f"Тимчасово сховати без видалення: /toggleproduct {esc(product['id'])}")
        return
    await dbrun(db.delete_product, product["id"])
    await message.answer(f"🗑 Видалено: <b>{esc(product['name'])}</b> (<code>{esc(product['id'])}</code>).\n"
                         "Повернути можна командою /addproduct з тим самим id.")


@router.message(Command("toggleproduct"), F.from_user.id == ADMIN_ID)
async def cmd_toggleproduct(message: Message, command: CommandObject, db: Database) -> None:
    """Вмикає/вимикає наявність товару:  /toggleproduct <id>"""
    parts = (command.args or "").split()
    if len(parts) != 1:
        await message.answer("Використання: <code>/toggleproduct id</code>\nСписок id: /products")
        return
    state = await dbrun(db.toggle_product, parts[0])
    if state is None:
        await message.answer("Товар не знайдено. Список id: /products")
        return
    product = await dbrun(db.get_product, parts[0])
    await message.answer(
        f"{'✅ Тепер є в наявності' if state else '❌ Тепер немає в наявності'}: <b>{esc(product['name'])}</b>\n"
        "У Mini App зміна з'явиться за хвилину (або після повторного відкриття).")


@router.message(Command("setimg"), F.from_user.id == ADMIN_ID)
async def cmd_setimg(message: Message, command: CommandObject, db: Database) -> None:
    """Змінює фото товару:  /setimg <id> <url1, url2, url3>
    До 10 фото. У БД вони зберігаються єдиним рядком через кому: перше показується в каталозі, усі — в галереї картки."""
    parts = (command.args or "").strip().split(None, 1)
    urls = parse_images(parts[1]) if len(parts) == 2 else None
    if urls is None:
        await message.answer(
            "Використання: <code>/setimg id url1, url2, url3</code>\n"
            f"До {MAX_IMAGES} фото через кому. Перше показується в каталозі, усі — в галереї картки товару.\n"
            "Посилання — https://… або шлях у репозиторії, напр. <code>images/watch.jpg</code>")
        return
    if not await dbrun(db.set_img, parts[0], ",".join(urls)):
        await message.answer("Товар не знайдено. Список id: /products")
        return
    product = await dbrun(db.get_product, parts[0])
    await message.answer(f"✅ Фото змінено: <b>{esc(product['name'])}</b> — фото: {len(urls)}")


@router.message(Command("setprice"), F.from_user.id == ADMIN_ID)
async def cmd_setprice(message: Message, command: CommandObject, db: Database) -> None:
    """Змінює ціну товару:  /setprice <id> <ціна>"""
    parts = (command.args or "").split()
    if len(parts) != 2 or not re.fullmatch(r"\d{1,7}", parts[1]) or int(parts[1]) < 1:
        await message.answer("Використання: <code>/setprice id ціна</code>, напр. <code>/setprice bag 2590</code>")
        return
    if not await dbrun(db.set_price, parts[0], int(parts[1])):
        await message.answer("Товар не знайдено. Список id: /products")
        return
    product = await dbrun(db.get_product, parts[0])
    await message.answer(f"✅ Ціну змінено: <b>{esc(product['name'])}</b> — {money(product['price'])}\n"
                         "Нові замовлення рахуються за новою ціною одразу.\n"
                         "Якщо була знижка — її прибрано. Для знижки: /setdiscount")


SETDISCOUNT_USAGE = (
    "🏷 <b>Знижка на товар</b>\n\n"
    "<code>/setdiscount id нова_ціна [стара_ціна]</code>\n"
    "• <code>/setdiscount ring1 449</code> — поточна ціна стає закресленою, нова ціна — 449 ₴\n"
    "• <code>/setdiscount ring1 449 599</code> — стару ціну вказуєте самі\n"
    "• якщо знижка вже діє, а нова ціна ще нижча — закресленою лишається початкова ціна\n\n"
    "Прибрати: <code>/cleardiscount id</code> — повернути стару ціну, "
    "<code>/cleardiscount id keep</code> — лишити поточну ціну без закреслення.")


@router.message(Command("setdiscount"), F.from_user.id == ADMIN_ID)
async def cmd_setdiscount(message: Message, command: CommandObject, db: Database) -> None:
    """Знижка:  /setdiscount <id> <нова_ціна> [стара_ціна]"""
    parts = (command.args or "").split()
    if len(parts) not in (2, 3) or not all(re.fullmatch(r"\d{1,7}", x) and int(x) >= 1 for x in parts[1:]):
        await message.answer(SETDISCOUNT_USAGE)
        return
    old_price = int(parts[2]) if len(parts) == 3 else None
    status, product = await dbrun(db.set_discount, parts[0], int(parts[1]), old_price)
    if status == "not_found":
        await message.answer("Товар не знайдено. Список id: /products")
    elif status == "not_lower":
        await message.answer("Нова ціна має бути <b>нижчою</b> за стару. Перевірте числа або вкажіть стару ціну третім параметром.")
    else:
        await message.answer(f"🏷 Знижка діє: <b>{esc(product['name'])}</b>\n{price_text(product)}\n"
                             "У магазині з'явиться закреслена стара ціна й відсоток; замовлення рахуються за новою ціною.")


@router.message(Command("cleardiscount"), F.from_user.id == ADMIN_ID)
async def cmd_cleardiscount(message: Message, command: CommandObject, db: Database) -> None:
    """Прибирає знижку:  /cleardiscount <id> [keep]"""
    parts = (command.args or "").split()
    if len(parts) not in (1, 2) or (len(parts) == 2 and parts[1].lower() != "keep"):
        await message.answer(SETDISCOUNT_USAGE)
        return
    status, product = await dbrun(db.clear_discount, parts[0], len(parts) == 1)
    if status == "not_found":
        await message.answer("Товар не знайдено. Список id: /products")
    elif status == "no_discount":
        await message.answer("На цьому товарі немає знижки.")
    else:
        await message.answer(f"✅ Знижку прибрано: <b>{esc(product['name'])}</b> — {money(product['price'])}")


SALEALL_USAGE = (
    "🏷 <b>Масова знижка на весь каталог</b>\n\n"
    "<code>/saleall 20</code> — мінус 20% на ВСІ товари (від 1 до 90)\n"
    "<code>/saleall off</code> або <code>/resetprices</code> — скасувати й повернути початкові ціни\n\n"
    "• Знижка рахується від <b>початкової</b> ціни (збереженої в old_price), тому повторний запуск не «накопичує» її: "
    "після /saleall 20 команда /saleall 30 дасть −30% від початкової ціни, а не від уже зниженої.\n"
    "• Закреслена стара ціна й відсоток з'являються в магазині автоматично.\n"
    "• Індивідуальні знижки (/setdiscount) цією командою перераховуються так само, а /resetprices прибирає й їх.")


async def reset_all_prices(message: Message, db: Database) -> None:
    reset, total = await dbrun(db.reset_prices)
    if not reset:
        await message.answer("ℹ️ Знижок немає — усі ціни вже початкові.")
        return
    await message.answer(f"✅ Знижки скасовано: ціни повернено до початкових у <b>{reset}</b> з {total} товарів.")


@router.message(Command("saleall"), F.from_user.id == ADMIN_ID)
async def cmd_saleall(message: Message, command: CommandObject, db: Database) -> None:
    """Масова знижка у відсотках:  /saleall <1-90>  |  /saleall off"""
    arg = (command.args or "").strip().lower().rstrip("%").strip()
    if arg in ("off", "reset"):
        await reset_all_prices(message, db)
        return
    if not re.fullmatch(r"\d{1,3}", arg) or not 1 <= int(arg) <= 90:
        await message.answer(SALEALL_USAGE)
        return
    percent = int(arg)
    updated, total = await dbrun(db.sale_all, percent)
    report = f"✅ Знижка <b>−{percent}%</b> застосована: оновлено <b>{updated}</b> з {total} товарів."
    if updated < total:
        report += f"\n⚠️ Пропущено {total - updated}: знижка не змінила б їх ціну (надто низька ціна)."
    await message.answer(report + "\nЦіни рахуються від початкових. Скасувати: <code>/resetprices</code>")


@router.message(Command("resetprices"), F.from_user.id == ADMIN_ID)
async def cmd_resetprices(message: Message, db: Database) -> None:
    await reset_all_prices(message, db)


ADDPROMO_USAGE = (
    "🎟 <b>Створити промокод</b>\n\n"
    "<code>/addpromo КОД ЗНИЖКА [ліміт] [multi]</code>\n"
    "• <code>/addpromo SPRING10 10%</code> — мінус 10% (число без знака теж відсоток: <code>10</code>)\n"
    "• <code>/addpromo GIFT150 150₴</code> — фіксована сума (також <code>150грн</code>)\n"
    "• <code>/addpromo VIP15 15% 50</code> — лише на 50 замовлень\n"
    "• <code>/addpromo WELCOME5 5% multi</code> — один клієнт може застосовувати код багато разів "
    "(без <code>multi</code> код діє <b>один раз на клієнта</b>)\n\n"
    f"Код: 3–20 символів (латиниця, цифри, _ -). Відсоток 1–{COUPON_MAX_PERCENT}. "
    "Коди Колеса Фортуни (VAD10, SECOND20 тощо) використовувати не можна. "
    "На одне замовлення діє лише один бонус: промокод замінює бонус Колеса (той лишається до наступного разу).\n\n"
    "Список: /promos · видалити: /delpromo КОД")


@router.message(Command("addpromo"), F.from_user.id == ADMIN_ID)
async def cmd_addpromo(message: Message, command: CommandObject, db: Database) -> None:
    parts = (command.args or "").split()
    per_user = True
    if len(parts) >= 3 and parts[-1].lower() == "multi":
        per_user = False
        parts.pop()
    if len(parts) >= 3 and parts[2].lower() in COUPON_UNITS:      # «150 грн» з пробілом
        parts[1] += parts.pop(2)
    if len(parts) not in (2, 3):
        await message.answer(ADDPROMO_USAGE)
        return
    code = normalize_code(parts[0])
    discount = parse_discount_token(parts[1])
    max_uses = None
    if len(parts) == 3:
        if not re.fullmatch(r"\d{1,7}", parts[2]) or not 1 <= int(parts[2]) <= COUPON_MAX_USES:
            await message.answer("Ліміт використань — ціле число від 1.\n\n" + ADDPROMO_USAGE)
            return
        max_uses = int(parts[2])
    if not COUPON_RE.fullmatch(code):
        await message.answer("Код має містити 3–20 символів: латиниця, цифри, _ або -.\n\n" + ADDPROMO_USAGE)
        return
    if code in WHEEL_CODES:
        await message.answer(f"Код <b>{esc(code)}</b> зарезервований за Колесом Фортуни. Оберіть інший.")
        return
    if not discount:
        await message.answer(f"Некоректна знижка. Відсоток — від 1 до {COUPON_MAX_PERCENT}, "
                             f"сума — від 1 до {COUPON_MAX_FIXED} (з ₴ або грн).\n\n" + ADDPROMO_USAGE)
        return
    kind, value = discount
    if not await dbrun(db.add_coupon, code, kind, value, max_uses, per_user):
        await message.answer(f"Промокод <b>{esc(code)}</b> уже існує. Спершу видаліть його: <code>/delpromo {esc(code)}</code>")
        return
    limit = f"ліміт: {max_uses} використань" if max_uses else "без ліміту використань"
    who = "один раз на клієнта" if per_user else "багаторазовий для клієнта"
    await message.answer(f"✅ Промокод створено: <code>{esc(code)}</code> — {coupon_label({'kind': kind, 'value': value})}, {limit}, {who}.")


def coupon_line(c: dict) -> str:
    uses = f"{c['used']}/{c['max_uses']}" if c["max_uses"] else f"{c['used']} (без ліміту)"
    full = " ⛔ вичерпано" if c["max_uses"] and c["used"] >= c["max_uses"] else ""
    who = "1 раз/клієнт" if c.get("per_user", 1) else "багаторазовий"
    return f"<code>{esc(c['code'])}</code> — {coupon_label(c)} — використано {uses} — {who}{full}"


@router.message(Command("promos"), F.from_user.id == ADMIN_ID)
async def cmd_promos(message: Message, db: Database) -> None:
    items = await dbrun(db.list_coupons)
    if not items:
        await message.answer("Промокодів немає. Створіть: <code>/addpromo КОД 10%</code>")
        return
    text = "🎟 <b>Промокоди</b>\n" + "\n".join(coupon_line(c) for c in items)
    await message.answer(text + "\n\n<code>/addpromo</code> — створити · <code>/delpromo КОД</code> — видалити\n"
                                "Бонуси Колеса тут не показуються: вони видаються користувачам автоматично.")


@router.message(Command("delpromo"), F.from_user.id == ADMIN_ID)
async def cmd_delpromo(message: Message, command: CommandObject, db: Database) -> None:
    code = normalize_code(command.args)
    if not code or " " in (command.args or "").strip():
        await message.answer("Використання: <code>/delpromo КОД</code>. Список: /promos")
        return
    row = await dbrun(db.delete_coupon, code)
    if not row:
        await message.answer("Такого промокоду немає. Список: /promos")
        return
    await message.answer(f"🗑 Промокод <code>{esc(code)}</code> видалено (його використано {row['used']} р.). "
                         "Вже оформлені замовлення не змінюються.")


@router.message(Command("giveall"), F.from_user.id == ADMIN_ID)
async def cmd_giveall(message: Message, command: CommandObject, db: Database) -> None:
    """Акція: додати спроби ВСІМ користувачам:  /giveall <кількість>"""
    try:
        amount = int((command.args or "").split()[0])
    except (ValueError, IndexError):
        await message.answer("Використання: <code>/giveall 1</code> — +1 спроба кожному користувачу бота.")
        return
    if amount == 0 or abs(amount) > 20:
        await message.answer("Вкажіть кількість від 1 до 20 (або від −1 до −20).")
        return
    count = await dbrun(db.add_spins_all, amount)
    await message.answer(f"✅ Нараховано {amount:+d} {plural(abs(amount), 'спробу', 'спроби', 'спроб')} "
                         f"усім користувачам: <b>{count}</b>.\nПобачать нове значення, коли заново відкриють Mini App.")


@router.message(Command("spins"), F.from_user.id == ADMIN_ID)
async def cmd_spins(message: Message, command: CommandObject, db: Database) -> None:
    """Адмін дивиться стан користувача:  /spins <ID або @username>"""
    if not command.args:
        await message.answer("Використання: <code>/spins 123456789</code> або <code>/spins @username</code>")
        return
    user = await dbrun(db.find_user, command.args.split()[0])
    if not user:
        await message.answer("Користувача не знайдено.")
        return
    promo = await dbrun(db.get_active_promo, user["user_id"])
    promo_line = (f"{promo['code']} (ще {human_left(promo['expires_at'] - time.time())})" if promo else "немає")
    await message.answer(
        f"👤 {esc(user['first_name'] or '—')} (ID <code>{user['user_id']}</code>, "
        f"{('@' + esc(user['username'])) if user['username'] else 'без username'})\n"
        f"Спроб усього: {user['spins_total']}, використано: {user['spins_used']}, "
        f"<b>доступно: {max(0, user['spins_total'] - user['spins_used'])}</b>\n"
        f"Запросив друзів: {user['referrals']}\n"
        f"Активний промокод: {promo_line}")


@router.message(Command("backup"), F.from_user.id == ADMIN_ID)
async def cmd_backup(message: Message, db: Database) -> None:
    """Лише для адміна: надсилає свіжу копію бази vadrine.db (страховка на безкоштовному Render)."""
    path = os.path.join(tempfile.gettempdir(), "vadrine_backup.db")
    await dbrun(db.snapshot, path)                       # цілісна копія, а не «сирий» файл із WAL
    try:
        await message.answer_document(FSInputFile(path, filename="vadrine.db"),
                                      caption="💾 Резервна копія бази vadrine")
    finally:
        try:
            os.remove(path)
        except OSError:
            pass


# ======================================================================
# АКТИВНІСТЬ КОРИСТУВАЧІВ: last_seen_at оновлюється при будь-якій взаємодії з ботом (middleware) та при запитах
# Mini App (API + /api/ping раз на 60 с). Запис — не частіше разу на ACTIVITY_THROTTLE секунд на користувача.
# ======================================================================
_LAST_TOUCH: dict[int, float] = {}


async def record_activity(db: Database, user_id: int, force: bool = False) -> None:
    now = time.monotonic()
    if not force and now - _LAST_TOUCH.get(user_id, -1e9) < ACTIVITY_THROTTLE:
        return
    _LAST_TOUCH[user_id] = now
    if len(_LAST_TOUCH) > 20000:                              # дрібне прибирання, щоб словник не ріс безкінечно
        for uid in [u for u, t in _LAST_TOUCH.items() if now - t > 600]:
            _LAST_TOUCH.pop(uid, None)
    try:
        await dbrun(db.touch_user, user_id)
    except Exception:                                          # збій статистики ніколи не ламає відповідь користувачу
        log.warning("Не вдалося оновити last_seen_at для %s", user_id, exc_info=True)


class ActivityMiddleware(BaseMiddleware):
    """Outer-middleware: кожне повідомлення / натискання кнопки в ПРИВАТНОМУ чаті з ботом = користувач активний."""

    async def __call__(self, handler, event, data):
        user, db = data.get("event_from_user"), data.get("db")
        chat = getattr(event, "chat", None) or getattr(getattr(event, "message", None), "chat", None)
        if user is not None and db is not None and not user.is_bot and (chat is None or chat.type == "private"):
            await record_activity(db, user.id)
        return await handler(event, data)


router.message.outer_middleware(ActivityMiddleware())
router.callback_query.outer_middleware(ActivityMiddleware())


# ---------- /stats: статистика активності (тільки адмін) ----------
STATS_KB = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="🔄 Оновити", callback_data="stats:refresh")]])


async def stats_text(db: Database) -> str:
    st = await dbrun(db.activity_stats)
    lines = ["📊 <b>Статистика VADRINE</b>", "",
             f"🟢 Онлайн зараз (5 хв): <b>{st['online']}</b>",
             f"📅 За сьогодні (24 год): <b>{st['day']}</b>",
             f"🗓 За тиждень (7 днів): <b>{st['week']}</b>",
             f"📆 За місяць (30 днів): <b>{st['month']}</b>", "",
             f"👥 Всього користувачів у базі: <b>{st['total']}</b> (+{st['new_day']} нових за сьогодні)"]
    if st["blocked"]:
        lines.append(f"🚫 Заблокували бота: {st['blocked']}")
    lines += ["", f"🕒 Оновлено: {datetime.now(KYIV).strftime('%H:%M:%S')}"]
    return "\n".join(lines)


@router.message(Command("stats"), F.from_user.id == ADMIN_ID)
async def cmd_stats(message: Message, db: Database) -> None:
    await message.answer(await stats_text(db), reply_markup=STATS_KB)


@router.callback_query(F.data == "stats:refresh", F.from_user.id == ADMIN_ID)
async def on_stats_refresh(callback: CallbackQuery, db: Database) -> None:
    """«🔄 Оновити»: редагує те саме повідомлення актуальними цифрами."""
    if not isinstance(callback.message, Message):
        await callback.answer("Повідомлення вже недоступне. Надішліть /stats ще раз.", show_alert=True)
        return
    try:
        await callback.message.edit_text(await stats_text(db), reply_markup=STATS_KB)
        await callback.answer("Оновлено")
    except TelegramBadRequest as exc:
        if "not modified" in str(exc).lower():                 # ті самі цифри в ту саму секунду
            await callback.answer("Без змін")
        else:
            raise


# ======================================================================
# РОЗСИЛКИ (тільки адмін): /broadcast → пост → прев'ю → «✅ Розіслати» → звіт.
# Пост — текст, одне фото або альбом фото (2–10) з підписом; HTML-форматування зберігається.
# Користувачі беруться з таблиці users (user_id зберігається при /start). Хто заблокував бота — позначається
# (users.blocked=1) і пропускається в наступних розсилках, доки не напише боту знову.
# ======================================================================
BROADCAST_DELAY = 0.05          # пауза між отримувачами (для альбому множиться на кількість фото: Telegram рахує кожне)
BROADCAST_ALBUM_WAIT = 1.0      # скільки секунд чекаємо решту фото альбому після останньої частини
BROADCAST_MAX_RETRIES = 8       # повторів на одного отримувача (flood-wait / мережа)
CAPTION_LIMIT, TEXT_LIMIT = 1024, 4096


class Broadcast(StatesGroup):
    waiting = State()           # чекаємо пост від адміна
    confirm = State()           # прев'ю показано, чекаємо «Розіслати» / «Скасувати»


_broadcast: dict | None = None  # поточна розсилка: {"stop": Event, "task": Task}; None — розсилки немає
_bc_albums: dict[tuple[int, str], dict] = {}


def broadcast_running() -> bool:
    return _broadcast is not None


def _utf16_len(text: str | None) -> int:
    """Ліміти Telegram рахуються в UTF-16: емодзі — 2 символи."""
    return len((text or "").encode("utf-16-le")) // 2


def build_post(messages: list[Message]) -> tuple[dict | None, str]:
    """Повідомлення(я) адміна → пост {kind, photos, text} або (None, причина). text — HTML (html_text зберігає
    жирний, курсив, посилання тощо). Для альбому підпис береться з першого повідомлення, що його має."""
    messages = sorted(messages, key=lambda m: m.message_id)
    if len(messages) > 1 or messages[0].photo:
        photos, caption, plain = [], None, ""
        for m in messages:
            if not m.photo:
                return None, "В альбомі підтримуються лише фото (без відео та файлів)."
            photos.append(m.photo[-1].file_id)               # найбільший розмір
            if caption is None and m.caption:
                caption, plain = m.html_text, m.caption
        if len(photos) > 10:
            return None, "В альбомі не може бути більше 10 фото."
        if _utf16_len(plain) > CAPTION_LIMIT:
            return None, f"Підпис задовгий: {_utf16_len(plain)} символів, ліміт Telegram — {CAPTION_LIMIT}."
        return {"kind": "album" if len(photos) > 1 else "photo", "photos": photos, "text": caption or ""}, ""
    m = messages[0]
    if m.text:
        if _utf16_len(m.text) > TEXT_LIMIT:
            return None, f"Текст задовгий: {_utf16_len(m.text)} символів, ліміт Telegram — {TEXT_LIMIT}."
        return {"kind": "text", "photos": [], "text": m.html_text}, ""
    return None, "Підтримуються: текст, одне фото або альбом фото (2–10) з підписом."


async def send_post(bot: Bot, chat_id: int, post: dict) -> None:
    """Надсилає пост одному чату: альбом — send_media_group (підпис лише на першому фото), фото — send_photo,
    текст — send_message. Форматування — HTML."""
    text = post["text"] or None
    if post["kind"] == "album":
        media = [InputMediaPhoto(media=file_id, caption=text if i == 0 else None, parse_mode=ParseMode.HTML)
                 for i, file_id in enumerate(post["photos"])]
        await bot.send_media_group(chat_id, media)
    elif post["kind"] == "photo":
        await bot.send_photo(chat_id, post["photos"][0], caption=text, parse_mode=ParseMode.HTML)
    else:
        await bot.send_message(chat_id, text, parse_mode=ParseMode.HTML)


def post_label(post: dict) -> str:
    return {"album": f"альбом із {len(post['photos'])} фото" + (" + підпис" if post["text"] else ""),
            "photo": "фото" + (" + підпис" if post["text"] else ""), "text": "текст"}[post["kind"]]


async def collect_broadcast_parts(message: Message, on_ready) -> None:
    """Одне повідомлення — одразу on_ready([його]). Альбом: Telegram шле кожне фото окремим повідомленням з однаковим
    media_group_id, тому збираємо частини й викликаємо on_ready ОДИН раз, коли BROADCAST_ALBUM_WAIT с після
    останньої частини нічого нового немає. Сортування за message_id робить build_post."""
    if not message.media_group_id:
        await on_ready([message])
        return
    key = (message.chat.id, str(message.media_group_id))
    loop = asyncio.get_running_loop()
    entry = _bc_albums.get(key)
    if entry is None:
        entry = _bc_albums[key] = {"msgs": {}, "ts": loop.time()}

        async def finalize() -> None:
            try:
                while True:
                    remaining = entry["ts"] + BROADCAST_ALBUM_WAIT - loop.time()
                    if remaining <= 0:
                        break
                    await asyncio.sleep(remaining)
                done = _bc_albums.pop(key, None)
                if done:
                    await on_ready(list(done["msgs"].values()))
            except Exception:
                _bc_albums.pop(key, None)
                log.exception("Помилка збору альбому для розсилки")

        entry["task"] = asyncio.create_task(finalize())
    entry["msgs"][message.message_id] = message
    entry["ts"] = loop.time()


def broadcast_kb(draft_id: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✅ Розіслати", callback_data=f"bc:go:{draft_id}"),
        InlineKeyboardButton(text="❌ Скасувати", callback_data=f"bc:no:{draft_id}"),
    ]])


STOP_KB = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="⏹ Зупинити розсилку", callback_data="bc:stop")]])


@router.message(Command("broadcast"), F.from_user.id == ADMIN_ID)
async def cmd_broadcast(message: Message, state: FSMContext, db: Database) -> None:
    """Розсилка всім користувачам бота:  /broadcast → надсилаєте пост → прев'ю → підтвердження."""
    if broadcast_running():
        await message.answer("⏳ Розсилка вже триває. Дочекайтесь звіту або зупиніть її: /stopbroadcast")
        return
    total = len(await dbrun(db.broadcast_recipients))
    await state.set_state(Broadcast.waiting)
    await message.answer(
        "📣 <b>Розсилка</b>\n\n"
        "Надішліть пост, який отримають усі, хто запускав бота (зараз: <b>{}</b>, включно з вами):\n"
        "• <b>текст</b> — звичайне повідомлення;\n"
        "• <b>одне фото</b> з підписом;\n"
        "• <b>альбом фото</b> (2–10) з підписом — він піде сіткою, а текст буде під нею.\n\n"
        "Жирний шрифт, курсив, посилання й емодзі збережуться. "
        "Підпис — до {} символів, текст — до {}.\n"
        "Перед відправкою я покажу прев'ю. Скасувати: /cancel".format(total, CAPTION_LIMIT, TEXT_LIMIT))


@router.message(Command("stopbroadcast"), F.from_user.id == ADMIN_ID)
async def cmd_stopbroadcast(message: Message) -> None:
    if not broadcast_running():
        await message.answer("Зараз розсилка не виконується.")
        return
    _broadcast["stop"].set()
    await message.answer("⏹ Зупиняю розсилку… Звіт надійде за мить.")


def _fmt_duration(seconds: float) -> str:
    seconds = int(seconds)
    return f"{seconds // 60} хв {seconds % 60} с" if seconds >= 60 else f"{seconds} с"


async def deliver(bot: Bot, chat_id: int, post: dict, errors: dict) -> str:
    """Надсилає пост одному користувачу. Повертає 'ok' | 'blocked' | 'failed'.
    TelegramRetryAfter — чекаємо e.retry_after і повторюємо; TelegramForbiddenError — користувач заблокував бота."""
    attempts = 0
    while True:
        try:
            await send_post(bot, chat_id, post)
            return "ok"
        except TelegramRetryAfter as exc:
            attempts += 1
            if attempts > BROADCAST_MAX_RETRIES:
                errors["flood-wait: не вдалося пробитись"] = errors.get("flood-wait: не вдалося пробитись", 0) + 1
                return "failed"
            log.warning("Розсилка: flood-wait %s с (chat %s)", exc.retry_after, chat_id)
            await asyncio.sleep(exc.retry_after)
        except TelegramForbiddenError:
            return "blocked"
        except TelegramNetworkError as exc:                 # збій мережі / таймаут — кілька спроб із паузою
            attempts += 1
            if attempts > 3:
                key = f"мережа: {exc.__class__.__name__}"
                errors[key] = errors.get(key, 0) + 1
                return "failed"
            await asyncio.sleep(1.5 * attempts)
        except TelegramAPIError as exc:                     # напр. «chat not found» — повторювати марно
            key = (getattr(exc, "message", None) or str(exc)).split("\n")[0][:80]      # без службового префікса aiogram
            errors[key] = errors.get(key, 0) + 1
            return "failed"
        except Exception as exc:                            # одна несподівана помилка не повинна обірвати всю розсилку
            log.exception("Розсилка: несподівана помилка (chat %s)", chat_id)
            key = f"помилка: {exc.__class__.__name__}"
            errors[key] = errors.get(key, 0) + 1
            return "failed"


async def run_broadcast(bot: Bot, db: Database, admin_chat: int, progress: Message | None, post: dict,
                        recipients: list[int], stop: asyncio.Event) -> None:
    """Розсилка у фоновій задачі: пауза BROADCAST_DELAY між отримувачами, облік доставлених / заблокованих / помилок,
    періодичне оновлення прогресу й підсумковий звіт адміну."""
    global _broadcast
    started = time.monotonic()
    ok = blocked = failed = done = 0
    blocked_ids: list[int] = []
    errors: dict[str, int] = {}
    delay = BROADCAST_DELAY * max(1, len(post["photos"]))   # альбом із N фото = N повідомлень для лімітів Telegram
    last_edit = started
    try:
        for uid in recipients:
            if stop.is_set():
                break
            result = await deliver(bot, uid, post, errors)
            done += 1
            if result == "ok":
                ok += 1
            elif result == "blocked":
                blocked += 1
                blocked_ids.append(uid)
            else:
                failed += 1
            now = time.monotonic()
            if progress and (done % 25 == 0 or now - last_edit >= 5) and done < len(recipients):
                last_edit = now
                try:
                    await progress.edit_text(f"📤 Розсилка: <b>{done}/{len(recipients)}</b>\n"
                                             f"✅ {ok} · 🚫 {blocked} · ⚠️ {failed}", reply_markup=STOP_KB)
                except TelegramAPIError:
                    pass
            await asyncio.sleep(delay)
    except Exception:
        log.exception("Розсилку перервано через помилку")
    finally:
        try:
            await dbrun(db.mark_blocked, blocked_ids)
        except Exception:
            log.exception("Не вдалося позначити заблокованих")
        stopped = stop.is_set() and done < len(recipients)
        lines = [("⏹ <b>Розсилку зупинено</b>" if stopped else "📣 <b>Розсилку завершено</b>"), "",
                 f"👥 Отримувачів у списку: <b>{len(recipients)}</b>" + (f" (оброблено {done})" if done != len(recipients) else ""),
                 f"✅ Доставлено: <b>{ok}</b>",
                 f"🚫 Заблокували бота: <b>{blocked}</b>" + (" — позначені, у наступних розсилках пропускатимуться" if blocked else ""),
                 f"⚠️ Помилки: <b>{failed}</b>"]
        if errors:
            top = sorted(errors.items(), key=lambda kv: -kv[1])[:3]
            lines.append("   " + "; ".join(f"{esc(k)} ×{v}" for k, v in top))
        lines.append(f"⏱ Тривалість: {_fmt_duration(time.monotonic() - started)}")
        log.info("Розсилка: усього %s, доставлено %s, заблоковано %s, помилок %s", len(recipients), ok, blocked, failed)
        _broadcast = None                                   # звільняємо слот до звіту: адмін одразу може запускати наступну
        try:
            if progress:
                await progress.edit_reply_markup(reply_markup=None)
        except TelegramAPIError:
            pass
        try:
            await bot.send_message(admin_chat, "\n".join(lines))
        except TelegramAPIError:
            log.exception("Не вдалося надіслати звіт про розсилку")


# ======================================================================
# АДМІНКА КАТАЛОГУ НА FSM: покрокове додавання / редагування товарів, фото — на ImgBB.
# Усі обробники нижче — після звичайних команд, щоб команди (/products, /cancel …) працювали і під час діалогу.
# Стан діалогу зберігається в пам'яті (MemoryStorage): після перезапуску бота незавершений діалог скидається.
# ======================================================================
class AddProduct(StatesGroup):
    pid = State()
    name = State()
    price = State()
    desc = State()
    photos = State()
    uploading = State()      # фото вже завантажуються: нові частини альбому ігноруємо


class EditProduct(StatesGroup):
    value = State()          # чекаємо нове значення назви / ціни / опису
    photos = State()         # чекаємо нові фото (замінять поточні)
    uploading = State()


class PhotoUploadError(Exception):
    """Не вдалося завантажити фото на ImgBB (текст — для адміна)."""


def imgbb_ready() -> bool:
    return bool(IMGBB_API_KEY) and "ВСТАВТЕ" not in IMGBB_API_KEY


async def upload_photo_to_imgbb(bot: Bot, photo) -> str:
    """Завантажує фото в пам'ять (io.BytesIO) і відправляє на ImgBB. photo — PhotoSize / Document або file_id.
    Повертає пряме посилання на зображення (data.url)."""
    if not imgbb_ready():
        raise PhotoUploadError("не задано IMGBB_API_KEY (Render → Environment)")
    buf = io.BytesIO()
    try:
        await bot.download(photo, destination=buf)
    except TelegramAPIError as exc:
        raise PhotoUploadError(f"Telegram не віддав файл ({exc})") from exc
    form = aiohttp.FormData()
    form.add_field("key", IMGBB_API_KEY)                  # ключ — у тілі запиту, а не в URL (щоб не потрапив у логи)
    form.add_field("image", buf.getvalue(), filename="photo.jpg", content_type="image/jpeg")
    try:
        async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=40)) as session:
            async with session.post(IMGBB_URL, data=form) as resp:
                payload = await resp.json(content_type=None)
    except (aiohttp.ClientError, asyncio.TimeoutError) as exc:
        raise PhotoUploadError(f"немає зв'язку з ImgBB ({exc.__class__.__name__})") from exc
    data = payload.get("data") if isinstance(payload, dict) else None
    url = data.get("url") if isinstance(data, dict) else None
    if not (isinstance(payload, dict) and payload.get("success") and url):
        reason = payload.get("error", {}).get("message") if isinstance(payload, dict) and isinstance(payload.get("error"), dict) else None
        raise PhotoUploadError(reason or "ImgBB повернув неочікувану відповідь")
    return url


async def upload_many(bot: Bot, items: list) -> list[str]:
    """Завантажує всі фото (до 3 одночасно), зберігаючи порядок. Якщо хоч одне не вдалося — помилка для всього набору."""
    sem = asyncio.Semaphore(3)

    async def one(item):
        async with sem:
            return await upload_photo_to_imgbb(bot, item)

    results = await asyncio.gather(*(one(i) for i in items), return_exceptions=True)
    for number, result in enumerate(results, 1):
        if isinstance(result, Exception):
            reason = str(result) if isinstance(result, PhotoUploadError) else f"{result.__class__.__name__}"
            raise PhotoUploadError(f"фото №{number}: {reason}")
    return list(results)


# --- альбоми (MediaGroup): Telegram надсилає кожне фото альбому окремим повідомленням ---
ALBUM_WAIT = 1.2          # скільки секунд чекаємо решту фото альбому
_albums: dict[tuple[int, str], dict] = {}


def media_item(message: Message):
    """Фото (найбільший розмір) або файл-зображення → об'єкт для завантаження; None — якщо це не картинка."""
    if message.photo:
        return message.photo[-1]
    doc = message.document
    if doc is not None and (doc.mime_type or "").startswith("image/"):
        return doc
    return None


async def collect_album(message: Message, on_ready) -> None:
    """Одне фото — одразу on_ready([фото]). Альбом: збираємо всі частини (за media_group_id) і викликаємо on_ready
    ОДИН раз, коли надходження стихло; порядок — за message_id, як у альбомі."""
    item = media_item(message)
    if item is None:
        return
    if not message.media_group_id:
        await on_ready([item])
        return
    key = (message.chat.id, str(message.media_group_id))
    entry = _albums.get(key)
    if entry is None:
        entry = _albums[key] = {"items": {}}

        async def finalize() -> None:
            try:
                await asyncio.sleep(ALBUM_WAIT)
                done = _albums.pop(key, None)
                if done:
                    await on_ready([it for _, it in sorted(done["items"].items())][:MAX_IMAGES])
            except Exception:
                log.exception("Помилка обробки альбому")

        entry["task"] = asyncio.create_task(finalize())
    entry["items"][message.message_id] = item


# --- спільна валідація полів ---
COMMAND_IN_DIALOG = "Це схоже на команду. Завершіть діалог відповіддю або надішліть /cancel."


def validate_field(field: str, text: str) -> tuple[object, str]:
    """(значення, помилка). Для опису «-» означає порожній опис."""
    text = text.strip()
    if field == "name":
        return (text, "") if 1 <= len(text) <= 120 else (None, "😕 Назва: від 1 до 120 символів.")
    if field == "price":
        digits = text.replace(" ", "")
        return (int(digits), "") if re.fullmatch(r"\d{1,7}", digits) and int(digits) >= 1 else (None, "😕 Ціна: ціле число більше нуля, напр. 1299.")
    if field == "desc":
        if text == "-":
            return "", ""
        return (text, "") if len(text) <= 600 else (None, "😕 Опис: до 600 символів.")
    return None, "Невідоме поле."


def product_summary(p: dict) -> str:
    photos = len([u for u in (p["img"] or "").split(",") if u.strip()])
    desc = (esc(p["desc"][:300]) + ("…" if len(p["desc"]) > 300 else "")) if p["desc"] else "—"
    return (f"✏️ <b>{esc(p['name'])}</b> (<code>{esc(p['id'])}</code>)\n"
            f"Ціна: {price_text(p)}\n"
            f"Наявність: {'✅ є' if p['available'] else '❌ немає'}\n"
            f"Фото: {photos}\n"
            f"Опис: {desc}\n\nЩо змінити?")


def edit_menu(pid: str) -> InlineKeyboardMarkup:
    def btn(text: str, data: str) -> InlineKeyboardButton:
        return InlineKeyboardButton(text=text, callback_data=data)

    return InlineKeyboardMarkup(inline_keyboard=[
        [btn("✏️ Назва", f"ed:name:{pid}"), btn("💰 Ціна", f"ed:price:{pid}")],
        [btn("📝 Опис", f"ed:desc:{pid}"), btn("🖼 Фото", f"ed:photo:{pid}")],
        [btn("✅ Готово", "ed:done")],
    ])


async def show_edit_menu(message: Message, db: Database, pid: str, prefix: str = "") -> None:
    product = await dbrun(db.get_product, pid)
    if not product:
        await message.answer("Товар не знайдено (можливо, його видалили).")
        return
    await message.answer((prefix + "\n\n" if prefix else "") + product_summary(product), reply_markup=edit_menu(pid))


@router.message(Command("cancel"), F.from_user.id == ADMIN_ID)
async def cmd_cancel(message: Message, state: FSMContext) -> None:
    if await state.get_state() is None:
        await message.answer("Немає активного діалогу.")
        return
    await state.clear()
    await message.answer("❌ Скасовано. Нічого не змінено.")
    if broadcast_running():
        await message.answer("ℹ️ Розсилка, що вже триває, не скасовується цією командою. Зупинити її: /stopbroadcast")


@router.message(Command("editproduct"), F.from_user.id == ADMIN_ID)
async def cmd_editproduct(message: Message, command: CommandObject, state: FSMContext, db: Database) -> None:
    """Меню редагування товару:  /editproduct <id>"""
    parts = (command.args or "").split()
    if len(parts) != 1:
        await message.answer("Використання: <code>/editproduct id</code>\nСписок id: /products")
        return
    product = await dbrun(db.get_product, parts[0].lower())
    if not product:
        await message.answer("Товар не знайдено. Список id: /products")
        return
    await state.clear()
    await message.answer(product_summary(product), reply_markup=edit_menu(product["id"]))


# ---------------------------- додавання товару ----------------------------
async def start_add_dialog(message: Message, state: FSMContext) -> None:
    await state.clear()
    await state.set_state(AddProduct.pid)
    warn = "" if imgbb_ready() else "\n⚠️ IMGBB_API_KEY не задано — фото не завантажаться (на кроці 5 надішліть «-»)."
    await message.answer(
        "➕ <b>Новий товар</b> — крок 1/5\n"
        "Введіть <b>ID</b> латиницею (цифри та _ дозволені), напр. <code>bag_lv</code>.\n"
        "/cancel — скасувати" + warn)


@router.message(AddProduct.pid, F.text, F.from_user.id == ADMIN_ID)
async def add_step_pid(message: Message, state: FSMContext, db: Database) -> None:
    pid = message.text.strip().lower()
    if pid.startswith("/"):
        await message.answer(COMMAND_IN_DIALOG)
        return
    if not re.fullmatch(r"[a-z0-9_]{2,32}", pid):
        await message.answer("😕 ID: лише латиниця, цифри та _ (2–32 символи). Спробуйте ще раз або /cancel.")
        return
    if await dbrun(db.get_product, pid):
        await message.answer(f"Товар <code>{esc(pid)}</code> уже існує. Введіть інший ID "
                             f"(змінити наявний: /editproduct {esc(pid)}).")
        return
    await state.update_data(pid=pid)
    await state.set_state(AddProduct.name)
    await message.answer("Крок 2/5. Введіть <b>назву</b> товару.")


@router.message(AddProduct.name, F.text, F.from_user.id == ADMIN_ID)
async def add_step_name(message: Message, state: FSMContext) -> None:
    if message.text.startswith("/"):
        await message.answer(COMMAND_IN_DIALOG)
        return
    value, error = validate_field("name", message.text)
    if error:
        await message.answer(error + " Спробуйте ще раз або /cancel.")
        return
    await state.update_data(name=value)
    await state.set_state(AddProduct.price)
    await message.answer("Крок 3/5. Введіть <b>ціну</b> (ціле число, грн).")


@router.message(AddProduct.price, F.text, F.from_user.id == ADMIN_ID)
async def add_step_price(message: Message, state: FSMContext) -> None:
    if message.text.startswith("/"):
        await message.answer(COMMAND_IN_DIALOG)
        return
    value, error = validate_field("price", message.text)
    if error:
        await message.answer(error + " Спробуйте ще раз або /cancel.")
        return
    await state.update_data(price=value)
    await state.set_state(AddProduct.desc)
    await message.answer("Крок 4/5. Введіть <b>опис</b> (до 600 символів) або «-», якщо без опису.")


@router.message(AddProduct.desc, F.text, F.from_user.id == ADMIN_ID)
async def add_step_desc(message: Message, state: FSMContext) -> None:
    if message.text.startswith("/"):
        await message.answer(COMMAND_IN_DIALOG)
        return
    value, error = validate_field("desc", message.text)
    if error:
        await message.answer(error + " Спробуйте ще раз або /cancel.")
        return
    await state.update_data(desc=value)
    await state.set_state(AddProduct.photos)
    await message.answer("Крок 5/5. Надішліть <b>фото</b>: одне або альбом (до 10). «-» — без фото.")


async def finish_add(message: Message, state: FSMContext, bot: Bot, db: Database, items: list) -> None:
    """Завантажує фото на ImgBB (якщо є) і зберігає новий товар. Викликається один раз на фото / альбом."""
    if await state.get_state() != AddProduct.photos.state:
        return                                           # пізня частина альбому або повторний виклик — ігноруємо
    await state.set_state(AddProduct.uploading)
    urls: list[str] = []
    if items:
        await message.answer(f"⏳ Завантажую фото ({len(items)}) на ImgBB…")
        try:
            urls = await upload_many(bot, items)
        except PhotoUploadError as exc:
            await state.set_state(AddProduct.photos)
            await message.answer(f"❌ Не вдалося завантажити: {esc(str(exc))}\n"
                                 "Надішліть фото ще раз, «-» — без фото, /cancel — скасувати.")
            return
    data = await state.get_data()
    product = {"id": data["pid"], "name": data["name"], "price": data["price"], "desc": data.get("desc", ""),
               "emoji": "🛍", "img": ",".join(urls)}
    created = await dbrun(db.add_product, product)
    await state.clear()
    if not created:
        await message.answer(f"Товар <code>{esc(product['id'])}</code> уже існує — нічого не додано.")
        return
    await message.answer(f"✅ Товар додано: <b>{esc(product['name'])}</b> — {money(product['price'])}\n"
                         f"id: <code>{esc(product['id'])}</code> · фото: {len(urls)}\n"
                         "У магазині з'явиться за хвилину (або після повторного відкриття).\n"
                         f"Змінити: /editproduct {esc(product['id'])}")


@router.message(AddProduct.photos, F.content_type.in_({"photo", "document"}), F.from_user.id == ADMIN_ID)
async def add_step_photos(message: Message, state: FSMContext, bot: Bot, db: Database) -> None:
    if media_item(message) is None:
        await message.answer("Це не зображення. Надішліть фото, «-» — без фото, /cancel — скасувати.")
        return

    async def ready(items: list) -> None:
        await finish_add(message, state, bot, db, items)

    await collect_album(message, ready)


@router.message(AddProduct.photos, F.text, F.from_user.id == ADMIN_ID)
async def add_step_photos_text(message: Message, state: FSMContext, bot: Bot, db: Database) -> None:
    if message.text.strip() == "-":
        await finish_add(message, state, bot, db, [])
    else:
        await message.answer(COMMAND_IN_DIALOG if message.text.startswith("/")
                             else "Надішліть фото (одне або альбом), «-» — без фото, /cancel — скасувати.")


# ---------------------------- редагування товару ----------------------------
@router.callback_query(F.data.startswith("ed:"), F.from_user.id == ADMIN_ID)
async def cb_edit(callback: CallbackQuery, state: FSMContext, db: Database) -> None:
    parts = (callback.data or "").split(":", 2)           # ed:<дія>[:<id>]
    action, pid = parts[1], (parts[2] if len(parts) > 2 else "")
    msg = callback.message
    if action == "done":
        await state.clear()
        try:
            await msg.edit_reply_markup(reply_markup=None)
        except TelegramAPIError:
            pass
        await msg.answer("✅ Готово.")
        await callback.answer()
        return
    product = await dbrun(db.get_product, pid)
    if not product:
        await callback.answer("Товар не знайдено", show_alert=True)
        return
    prompts = {
        "name": "✏️ Введіть нову <b>назву</b>.",
        "price": "💰 Введіть нову <b>ціну</b> (ціле число, грн)."
                 + (" Діючу знижку буде скинуто." if product.get("old_price") else ""),
        "desc": "📝 Введіть новий <b>опис</b> (до 600 символів) або «-», щоб очистити.",
    }
    if action in prompts:
        await state.set_state(EditProduct.value)
        await state.update_data(pid=pid, field=action)
        text = prompts[action] + "\n/cancel — скасувати"
    elif action == "photo":
        await state.set_state(EditProduct.photos)
        await state.update_data(pid=pid)
        text = ("🖼 Надішліть нові фото (одне або альбом до 10) — вони <b>замінять</b> поточні.\n"
                "«-» — прибрати всі фото. /cancel — скасувати.")
    else:
        await callback.answer()
        return
    try:
        await msg.edit_reply_markup(reply_markup=None)    # кнопки старого меню більше не потрібні
    except TelegramAPIError:
        pass
    await msg.answer(text)
    await callback.answer()


@router.message(EditProduct.value, F.text, F.from_user.id == ADMIN_ID)
async def edit_step_value(message: Message, state: FSMContext, db: Database) -> None:
    if message.text.startswith("/"):
        await message.answer(COMMAND_IN_DIALOG)
        return
    data = await state.get_data()
    pid, field = data["pid"], data["field"]
    value, error = validate_field(field, message.text)
    if error:
        await message.answer(error + " Спробуйте ще раз або /cancel.")
        return
    updated = await dbrun(db.update_product, pid, {field: value})
    await state.clear()
    if not updated:
        await message.answer("Товар не знайдено (можливо, його видалили).")
        return
    await show_edit_menu(message, db, pid, "✅ Збережено.")


async def finish_edit_photos(message: Message, state: FSMContext, bot: Bot, db: Database, items: list) -> None:
    if await state.get_state() != EditProduct.photos.state:
        return
    await state.set_state(EditProduct.uploading)
    pid = (await state.get_data())["pid"]
    urls: list[str] = []
    if items:
        await message.answer(f"⏳ Завантажую фото ({len(items)}) на ImgBB…")
        try:
            urls = await upload_many(bot, items)
        except PhotoUploadError as exc:
            await state.set_state(EditProduct.photos)
            await message.answer(f"❌ Не вдалося завантажити: {esc(str(exc))}\nПоточні фото НЕ змінено. "
                                 "Надішліть фото ще раз, «-» — прибрати всі, /cancel — скасувати.")
            return
    updated = await dbrun(db.update_product, pid, {"img": ",".join(urls)})
    await state.clear()
    if not updated:
        await message.answer("Товар не знайдено (можливо, його видалили).")
        return
    await show_edit_menu(message, db, pid, f"✅ Фото замінено ({len(urls)})." if urls else "✅ Фото прибрано.")


@router.message(EditProduct.photos, F.content_type.in_({"photo", "document"}), F.from_user.id == ADMIN_ID)
async def edit_step_photos(message: Message, state: FSMContext, bot: Bot, db: Database) -> None:
    if media_item(message) is None:
        await message.answer("Це не зображення. Надішліть фото, «-» — прибрати всі, /cancel — скасувати.")
        return

    async def ready(items: list) -> None:
        await finish_edit_photos(message, state, bot, db, items)

    await collect_album(message, ready)


@router.message(EditProduct.photos, F.text, F.from_user.id == ADMIN_ID)
async def edit_step_photos_text(message: Message, state: FSMContext, bot: Bot, db: Database) -> None:
    if message.text.strip() == "-":
        await finish_edit_photos(message, state, bot, db, [])
    else:
        await message.answer(COMMAND_IN_DIALOG if message.text.startswith("/")
                             else "Надішліть фото (одне або альбом), «-» — прибрати всі, /cancel — скасувати.")


@router.message(AddProduct.uploading, F.from_user.id == ADMIN_ID)
@router.message(EditProduct.uploading, F.from_user.id == ADMIN_ID)
async def busy_uploading(message: Message) -> None:
    if media_item(message) is None:                       # решту частин альбому мовчки ігноруємо
        await message.answer("⏳ Зачекайте, фото ще завантажуються…")


_USER_LOCKS: "weakref.WeakValueDictionary[int, asyncio.Lock]" = weakref.WeakValueDictionary()


@router.message(F.web_app_data)
async def on_web_app_data(message: Message, bot: Bot, db: Database, scheduler: Scheduler) -> None:
    """Замовлення одного користувача обробляються ПО ЧЕРЗІ: інакше два майже одночасні замовлення прочитали б один
    і той самий бонус Колеса, і обидва отримали б знижку. (Другий рубіж — перевірка бонусу в consume_order.)"""
    lock = _USER_LOCKS.get(message.from_user.id)
    if lock is None:
        lock = _USER_LOCKS.setdefault(message.from_user.id, asyncio.Lock())
    async with lock:
        await _process_order(message, bot, db, scheduler)


async def _process_order(message: Message, bot: Bot, db: Database, scheduler: Scheduler) -> None:
    user = message.from_user
    await dbrun(db.upsert_user, user.id, user.first_name or "", user.username)

    # Бонус Колеса беремо з БАЗИ, а не з JSON — клієнт не може підробити знижку
    promo_row = await dbrun(db.get_active_promo, user.id)
    promo = promo_row["code"] if promo_row else None

    # Промокод адміна (поле coupon) ПЕРЕВІРЯЄМО ТУТ, на сервері: існування, код не з Колеса, ліміт використань.
    # Недійсний — замовлення не оформлюється (клієнт не отримає ціну, відмінну від тієї, що бачив).
    coupon = None
    coupon_code = extract_coupon(message.web_app_data.data)
    if coupon_code:
        if not RATE.allow(("coupon", user.id), *COUPON_RATE):         # той самий ліміт, що й у /api/coupon: код не підібрати
            await message.answer("Забагато спроб з промокодами. Зачекайте хвилину й повторіть.")
            return
        status, coupon = await dbrun(db.check_coupon, coupon_code, user.id)
        if status != "ok":
            log.info("Замовлення від %s заблоковано: промокод %s — %s", user.id, coupon_code, status)
            await message.answer(f"😕 Промокод <b>{esc(coupon_code)}</b>: {COUPON_MESSAGES[status]}\n"
                                 "Відкрийте магазин, приберіть або змініть промокод і оформіть замовлення ще раз.",
                                 reply_markup=webapp_keyboard(user.id))
            return

    products = await dbrun(db.get_products_map)          # актуальні ціни й наявність із бази
    try:
        order = parse_order(message.web_app_data.data, promo, products, coupon)   # з coupon бонус Колеса не діє
    except OutOfStockError as exc:
        # Замовлення НЕ оформлюється, промокод і спроби лишаються недоторканими
        names = ", ".join(esc(n) for n in exc.names)
        log.info("Замовлення від %s заблоковано, немає в наявності: %s", user.id, ", ".join(exc.names))
        await message.answer(
            f"😕 На жаль, зараз немає в наявності: <b>{names}</b>.\n"
            "Відкрийте магазин, зберіть кошик без цього товару й оформіть замовлення ще раз.",
            reply_markup=webapp_keyboard(user.id))
        return
    except ValueError as exc:
        log.warning("Невалідне замовлення від %s: %s", user.id, exc)
        await message.answer("😕 Не вдалося обробити замовлення. Відкрийте магазин і спробуйте ще раз.")
        return

    # Зберігаємо замовлення і ОДРАЗУ видаляємо промокод та кошик (одна транзакція)
    details = json.dumps({
        "items": [{"name": it["name"], "qty": it["qty"], "price": it["price"], "sum": it["sum"]} for it in order["items"]],
        "payment": order["payment"], "subtotal": order["subtotal"], "discount": order["discount"],
        "total": order["total"], "free_ship": order["free_ship"],
    }, ensure_ascii=False)
    used_code = coupon["code"] if coupon else promo
    try:
        order_id, created_at = await dbrun(db.consume_order, user.id, message.web_app_data.data,
                                           order["total"], used_code, details, coupon["code"] if coupon else None)
    except PromoGone:                                   # бонус Колеса вже витрачено в іншому замовленні / згорів
        await message.answer("😕 Бонус Колеса вже використано або його термін минув, тому знижку скасовано.\n"
                             "Відкрийте магазин — ціну буде перераховано — і оформіть замовлення ще раз.",
                             reply_markup=webapp_keyboard(user.id))
        return
    except CouponUnavailable as exc:                    # встигли вичерпати/видалити між перевіркою і записом
        await message.answer(f"😕 Промокод <b>{esc(coupon['code'])}</b>: {COUPON_MESSAGES[exc.status]}\n"
                             "Відкрийте магазин, приберіть промокод і оформіть замовлення ще раз.",
                             reply_markup=webapp_keyboard(user.id))
        return
    if coupon:
        scheduler.cancel_reminder(user.id)              # бонус Колеса (якщо був) лишається чинним — його таймер не чіпаємо
    else:
        scheduler.cancel_all(user.id)                   # таймери згорання і нагадування більше не потрібні
    order_no = order_number(order_id, created_at)
    log.info("Замовлення %s від %s на %s ₴, %s", order_no, user.id, order["total"],
             f"промокод адміна {coupon['code']}" if coupon else f"бонус Колеса {promo} видалено")

    try:
        await bot.send_message(ADMIN_ID, admin_text(order, order_no, message))
    except TelegramAPIError:
        log.exception("Не вдалося надіслати замовлення %s адміну (ADMIN_ID=%s)", order_no, ADMIN_ID)

    await message.answer(client_text(order, order_no), reply_markup=webapp_keyboard(user.id))


# ----------------------------------------------------------------------
# Розсилка: прийом поста, прев'ю, підтвердження (обробники станів — після звичайних команд)
# ----------------------------------------------------------------------
@router.message(StateFilter(Broadcast.waiting, Broadcast.confirm), F.from_user.id == ADMIN_ID)
async def on_broadcast_post(message: Message, state: FSMContext, bot: Bot, db: Database) -> None:
    """Приймає пост (текст / фото / альбом). Новий пост у стані підтвердження ЗАМІНЮЄ чернетку."""
    if message.text and message.text.startswith("/"):
        await message.answer("Це схоже на команду. Надішліть пост для розсилки або /cancel.")
        return

    async def ready(messages: list[Message]) -> None:
        post, problem = build_post(messages)
        if post is None:
            await message.answer(f"⚠️ {problem}\nНадішліть інший пост або /cancel.")
            return
        recipients = await dbrun(db.broadcast_recipients)
        if not recipients:
            await state.clear()
            await message.answer("Немає кому розсилати: в базі ще немає користувачів.")
            return
        try:                                                # прев'ю — це справжнє відправлення, тож заодно перевіряє розмітку
            await send_post(bot, message.chat.id, post)
        except TelegramAPIError as exc:
            await message.answer(f"⚠️ Telegram не прийняв цей пост: {esc(getattr(exc, 'message', None) or str(exc))}\n"
                                 "Перевірте форматування й надішліть ще раз або /cancel.")
            return
        draft_id = secrets.token_hex(4)
        await state.set_state(Broadcast.confirm)
        await state.update_data(post=post, draft_id=draft_id)
        await message.answer(
            f"👆 Так виглядатиме розсилка ({post_label(post)}).\n"
            f"Отримувачів: <b>{len(recipients)}</b>. Розіслати всім?\n"
            "<i>Щоб змінити пост — просто надішліть новий.</i>",
            reply_markup=broadcast_kb(draft_id))

    await collect_broadcast_parts(message, ready)


@router.callback_query(F.data.startswith("bc:"), F.from_user.id == ADMIN_ID)
async def on_broadcast_button(callback: CallbackQuery, state: FSMContext, bot: Bot, db: Database) -> None:
    global _broadcast
    action, _, arg = callback.data[3:].partition(":")
    msg = callback.message

    if action == "stop":
        if broadcast_running():
            _broadcast["stop"].set()
            await callback.answer("Зупиняю…")
        else:
            await callback.answer("Розсилка вже завершена.")
        return

    data = await state.get_data()
    if await state.get_state() != Broadcast.confirm.state or data.get("draft_id") != arg:
        await callback.answer("Ця чернетка вже неактуальна (її замінено, скасовано або надіслано).", show_alert=True)
        try:
            await msg.edit_reply_markup(reply_markup=None)
        except TelegramAPIError:
            pass
        return

    if action == "no":
        await state.clear()
        await callback.answer("Скасовано")
        await msg.edit_text("❌ Розсилку скасовано. Нічого не надіслано.")
        return

    if action == "go":
        if broadcast_running():
            await callback.answer("Розсилка вже триває.", show_alert=True)
            return
        stop = asyncio.Event()
        _broadcast = {"stop": stop, "task": None}           # слот займаємо СИНХРОННО — подвійний тап не запустить дві розсилки
        post = data["post"]
        await state.clear()
        recipients = await dbrun(db.broadcast_recipients)
        await callback.answer("Розсилку запущено")
        try:
            await msg.edit_text(f"🚀 Розсилку запущено: <b>{len(recipients)}</b> отримувачів ({post_label(post)}).\n"
                                "Звіт надійде після завершення.", reply_markup=STOP_KB)
        except TelegramAPIError:
            pass
        _broadcast["task"] = asyncio.create_task(run_broadcast(bot, db, msg.chat.id, msg, post, recipients, stop))
        return

    await callback.answer()


# ----------------------------------------------------------------------
# HTTP-API для Mini App (працює в одному процесі з ботом)
# ----------------------------------------------------------------------
def webapp_origin() -> str:
    p = urlparse(WEBAPP_URL)
    return f"{p.scheme}://{p.netloc}"


@web.middleware
async def cors_middleware(request: web.Request, handler):
    """Дозволяє запити лише з вашого сайту на GitHub Pages."""
    if request.method == "OPTIONS":
        response: web.StreamResponse = web.Response(status=204)
    else:
        try:
            response = await handler(request)
        except web.HTTPException as exc:
            response = exc
    origin = request.headers.get("Origin")
    if origin and origin == webapp_origin():
        response.headers["Access-Control-Allow-Origin"] = origin
        response.headers["Access-Control-Allow-Methods"] = "GET, POST, OPTIONS"
        response.headers["Access-Control-Allow-Headers"] = "Content-Type, X-Uid, X-Sig, X-Tg-Init-Data"
        response.headers["Access-Control-Max-Age"] = "600"
        response.headers["Vary"] = "Origin"
    response.headers.setdefault("X-Content-Type-Options", "nosniff")
    if request.path.startswith("/api/"):
        response.headers.setdefault("Cache-Control", "no-store")      # відповіді API з особистими даними не кешуємо
    return response


def auth_user(uid_raw, sig) -> int:
    try:
        uid = int(uid_raw)
    except (TypeError, ValueError):
        raise web.HTTPBadRequest(text="bad uid")
    if not check_sig(uid, sig):
        raise web.HTTPForbidden(text="bad signature")
    return uid


def request_auth(request: web.Request, body: dict | None = None) -> int:
    """Користувач із запиту. Облікові дані — у заголовках X-Uid / X-Sig (щоб підпис не потрапляв в URL і логи проксі);
    для сумісності приймаються й тіло POST, і query. Якщо передано Telegram initData — його підпис перевіряється
    і має належати тому самому користувачу."""
    h, q, b = request.headers, request.query, body or {}
    uid = auth_user(h.get("X-Uid") or b.get("uid") or q.get("uid"), h.get("X-Sig") or b.get("sig") or q.get("sig"))
    init = h.get("X-Tg-Init-Data")
    if init:
        if verify_init_data(init) != uid:
            raise web.HTTPForbidden(text="bad init data")
    elif REQUIRE_INIT_DATA:
        raise web.HTTPForbidden(text="init data required")
    return uid


async def read_json(request: web.Request) -> dict:
    try:
        data = await request.json()
    except Exception:
        raise web.HTTPBadRequest(text="bad json")
    if not isinstance(data, dict):
        raise web.HTTPBadRequest(text="bad json")
    return data


async def state_payload(db: Database, uid: int) -> dict:
    attempts = await dbrun(db.attempts_left, uid)
    promo = await dbrun(db.get_active_promo, uid)
    return {
        "ok": True,
        "attempts": attempts,
        "prize": {"code": promo["code"], "remaining": promo["expires_at"] - int(time.time())} if promo else None,
    }


async def api_health(_: web.Request) -> web.Response:
    return web.Response(text="ok")


async def api_state(request: web.Request) -> web.Response:
    db: Database = request.app["db"]
    uid = request_auth(request)
    rate_limit(uid, "state")
    await dbrun(db.ensure_user, uid)
    await record_activity(db, uid)
    return web.json_response(await state_payload(db, uid))


async def api_spin(request: web.Request) -> web.Response:
    db: Database = request.app["db"]
    scheduler: Scheduler = request.app["scheduler"]
    data = await read_json(request)
    uid = request_auth(request, data)
    rate_limit(uid, "spin")
    await record_activity(db, uid)

    # Приз обирає СЕРВЕР за вагами — клієнт на результат вплинути не може
    code = secrets.SystemRandom().choices(list(PRIZES), weights=[p["weight"] for p in PRIZES.values()])[0]   # CSPRNG: призи непередбачувані
    status, promo = await dbrun(db.spin, uid, code)

    if status == "ok":
        payload = await state_payload(db, uid)      # актуальний стан: спроби, що лишились, і чинний бонус (якщо є)
        payload["code"] = promo["code"]
        if promo["code"] == NO_PRIZE:
            log.info("Користувач %s: без виграшу", uid)
            payload["remaining"] = 0                # промокод не видано, таймер не потрібен
        else:
            scheduler.schedule_expiry(uid, promo["expires_at"])  # через 24 год промокод буде видалено
            log.info("Користувач %s виграв %s", uid, code)
            payload["remaining"] = promo["expires_at"] - int(time.time())
        return web.json_response(payload)

    payload = await state_payload(db, uid)
    payload.update(ok=False, error=status)  # 'no_attempts' або 'active_promo'
    return web.json_response(payload)


async def api_orders(request: web.Request) -> web.Response:
    """Історія замовлень користувача для Mini App (від нових до старих)."""
    db: Database = request.app["db"]
    uid = request_auth(request)
    rate_limit(uid, "orders")
    await record_activity(db, uid)
    rows = await dbrun(db.get_user_orders, uid, 20)
    products = await dbrun(db.get_products_map)
    return web.json_response({"ok": True, "orders": [order_view(r, products) for r in rows]})


async def api_track(request: web.Request) -> web.Response:
    """Статус посилки Нової Пошти для Mini App. Відстежувати можна лише ТТН зі СВОЇХ замовлень."""
    db: Database = request.app["db"]
    uid = request_auth(request)
    rate_limit(uid, "track")
    await record_activity(db, uid)
    ttn = re.sub(r"\s+", "", request.query.get("ttn", ""))
    if not TTN_RE.fullmatch(ttn):
        raise web.HTTPBadRequest(text="bad ttn")
    if not await dbrun(db.user_has_ttn, uid, ttn):
        return web.json_response({"ok": False, "error": "unknown_ttn"}, status=404)
    return web.json_response(await np_track(ttn))


async def api_products(request: web.Request) -> web.Response:
    """Публічний каталог для Mini App: актуальні товари, ціни й наявність прямо з бази."""
    db: Database = request.app["db"]
    items = await dbrun(db.list_products)
    products = [{**p, "available": bool(p["available"]),
                 "old_price": p["old_price"] if p["old_price"] and int(p["old_price"]) > int(p["price"]) else None}
                for p in items]
    return web.json_response({"ok": True, "products": products}, headers={"Cache-Control": "no-store"})


COUPON_HITS: dict = {}                                    # сумісність: те саме сховище, що й у RATE
COUPON_RATE = (12, 60)       # не більше 12 перевірок промокоду за 60 с на користувача (захист від підбору кодів)


class RateLimiter:
    """Ковзне вікно в пам'яті: allow(ключ, ліміт, вікно_секунд). Ключ — (назва_дії, id користувача)."""

    def __init__(self, store: dict) -> None:
        self.hits = store

    def allow(self, key: object, limit: int, window: int = 60) -> bool:
        now = time.time()
        hits = [t for t in self.hits.get(key, []) if now - t < window]
        if len(hits) >= limit:
            self.hits[key] = hits
            return False
        hits.append(now)
        self.hits[key] = hits
        if len(self.hits) > 5000:                          # дрібне прибирання, щоб словник не ріс безкінечно
            for k in [k for k, v in self.hits.items() if not v or now - v[-1] > 600]:
                self.hits.pop(k, None)
        return True


RATE = RateLimiter(COUPON_HITS)
API_LIMITS = {"state": 40, "orders": 20, "track": 10, "spin": 20, "cart": 120, "ping": 12}     # запитів за хвилину на користувача


def rate_limit(uid: int, action: str) -> None:
    if not RATE.allow((action, uid), API_LIMITS[action], 60):
        raise web.HTTPTooManyRequests(text="too many requests")


def coupon_rate_ok(uid: int) -> bool:
    return RATE.allow(("coupon", uid), *COUPON_RATE)


async def api_coupon(request: web.Request) -> web.Response:
    """Перевірка промокоду для Mini App (показати знижку до оформлення). Остаточна перевірка — при замовленні."""
    db: Database = request.app["db"]
    uid = request_auth(request)
    if not coupon_rate_ok(uid):
        return web.json_response({"ok": False, "error": "rate"}, headers={"Cache-Control": "no-store"})
    await record_activity(db, uid)
    status, row = await dbrun(db.check_coupon, request.query.get("code", ""), uid)
    if status != "ok":
        return web.json_response({"ok": False, "error": status}, headers={"Cache-Control": "no-store"})
    return web.json_response({"ok": True, "code": row["code"], "kind": row["kind"], "value": row["value"]},
                             headers={"Cache-Control": "no-store"})


async def api_ping(request: web.Request) -> web.Response:
    """POST /api/ping — «я тут». Mini App шле його раз на 60 с, поки вкладка активна; сервер оновлює last_seen_at.
    Автентифікація — як в усіх API: підпис посилання (X-Uid / X-Sig) + якщо Telegram передав initData (X-Tg-Init-Data),
    його HMAC-підпис і свіжість auth_date перевіряються і мають належати тому самому користувачу.
    (REQUIRE_INIT_DATA=1 робить initData обов'язковим.) Тіло запиту необов'язкове."""
    db: Database = request.app["db"]
    data = await read_json(request) if getattr(request, "can_read_body", True) else {}
    uid = request_auth(request, data)
    rate_limit(uid, "ping")
    await record_activity(db, uid, force=True)             # без тротлінгу: це і є «живий» сигнал
    return web.json_response({"ok": True})


async def api_cart(request: web.Request) -> web.Response:
    """Mini App повідомляє, скільки товарів у кошику — від цього залежить нагадування."""
    db: Database = request.app["db"]
    scheduler: Scheduler = request.app["scheduler"]
    data = await read_json(request)
    uid = request_auth(request, data)
    rate_limit(uid, "cart")
    await record_activity(db, uid)
    try:
        count = max(0, min(int(data.get("count", 0)), 99))
    except (TypeError, ValueError):
        raise web.HTTPBadRequest(text="bad count")

    await dbrun(db.set_cart, uid, count)
    promo = await dbrun(db.get_active_promo, uid)
    if count > 0 and promo and not promo["reminded"]:
        scheduler.schedule_reminder(uid)   # (пере)запускаємо відлік 30 хвилин
    else:
        scheduler.cancel_reminder(uid)     # кошик порожній / нагадування вже було / промокоду немає
    return web.json_response({"ok": True})


async def start_http_server(db: Database, scheduler: Scheduler) -> web.AppRunner:
    app = web.Application(middlewares=[cors_middleware])
    app["db"], app["scheduler"] = db, scheduler
    app.router.add_get("/", api_health)          # для Render і UptimeRobot
    app.router.add_get("/health", api_health)
    app.router.add_get("/api/state", api_state)
    app.router.add_get("/api/orders", api_orders)
    app.router.add_get("/api/track", api_track)
    app.router.add_get("/api/products", api_products)
    app.router.add_get("/api/coupon", api_coupon)
    app.router.add_post("/api/spin", api_spin)
    app.router.add_post("/api/cart", api_cart)
    app.router.add_post("/api/ping", api_ping)
    # access_log=None: інакше кожен запит (з uid та sig в URL) потрапляв би в логи сервера/Render
    runner = web.AppRunner(app, access_log=None)
    await runner.setup()
    port = int(os.getenv("PORT", "10000"))        # Render сам задає PORT
    await web.TCPSite(runner, "0.0.0.0", port).start()
    log.info("HTTP-сервер слухає порт %s (API для Mini App: %s)", port, PUBLIC_URL or "PUBLIC_URL не задано!")
    return runner


# ----------------------------------------------------------------------
async def main() -> None:
    if "ВСТАВТЕ" in BOT_TOKEN:
        raise SystemExit("Вкажіть BOT_TOKEN (змінна середовища або рядок у bot.py)")
    if ADMIN_ID == 123456789:
        # Раніше лише попередження. Але 123456789 — чийсь реальний Telegram-ID: з цим значенням адмін-команди
        # (включно з /backup) були б доступні стороннім. Запуск без власного ADMIN_ID заборонено.
        raise SystemExit("Вкажіть свій ADMIN_ID (змінна середовища або рядок у bot.py) — значення за замовчуванням небезпечне")
    if "ВАШ_НІК" in WEBAPP_URL:
        log.warning("WEBAPP_URL не змінено — кнопка відкриватиме неіснуючу сторінку!")
    if not imgbb_ready():
        log.warning("IMGBB_API_KEY не задано — фото в /addproduct та /editproduct не завантажуватимуться")
    if not PUBLIC_URL:
        log.warning("PUBLIC_URL не задано — Mini App не зможе звʼязатися з сервером (працюватиме без бази)")

    bot = Bot(token=BOT_TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    db = Database(DB_PATH)
    scheduler = Scheduler(bot, db)
    log.info("База даних: локальний SQLite (%s)", os.path.abspath(DB_PATH))
    if os.getenv("RENDER") and not os.path.abspath(DB_PATH).startswith("/var/data"):
        log.warning("Render без постійного диска: vadrine.db зникне при перезапуску/деплої "
                    "(спроби колеса й замовлення скинуться). Підключіть Render Disk і задайте DB_PATH=/var/data/vadrine.db")

    dp = Dispatcher(db=db, scheduler=scheduler)   # ці об'єкти потрапляють в обробники за іменем
    dp.include_router(router)

    await scheduler.restore()
    await setup_command_menu(bot)
    runner = await start_http_server(db, scheduler)
    try:
        # pending-оновлення НЕ скидаємо: замовлення, надіслані поки бот спав, не втратяться
        await bot.delete_webhook(drop_pending_updates=False)
        log.info("Бот запущено")
        await dp.start_polling(bot)
    finally:
        await runner.cleanup()
        db.close()


if __name__ == "__main__":
    asyncio.run(main())
