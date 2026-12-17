#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
LifeDesk - a personal productivity suite for the terminal.

LifeDesk keeps everything in a single SQLite database and bundles several
small tools behind one command line interface:

    * tasks       - projects, priorities, due dates, tags, recurrence
    * notes       - tagged notes with [[wiki links]], pinning and search
    * expenses    - spending log, monthly budgets, reports and anomalies
    * habits      - daily / weekly / weekday habits with streaks and heatmaps
    * time        - start/stop time tracking and a pomodoro timer
    * reports     - dashboard, weekly review, month calendar, global search
    * data        - JSON / CSV export, JSON import, database backup

Usage examples
--------------
    python lifedesk.py task add "Write report" --due friday --priority high
    python lifedesk.py task list
    python lifedesk.py task done 3
    python lifedesk.py note add "Ideas" --body "See [[Roadmap]]" --tags idea,work
    python lifedesk.py expense add 12.50 --category food --desc "Lunch"
    python lifedesk.py habit add "Read" --frequency daily
    python lifedesk.py habit log Read
    python lifedesk.py report dashboard
    python lifedesk.py demo          # fill a throwaway database with sample data

The file is organised in numbered sections so it is easy to navigate:

    1.  Utilities (errors, clock, colours, dates, money, tables, charts)
    2.  Database layer and migrations
    3.  Data models
    4.  Tag store, settings and project repositories
    5.  Task repository
    6.  Note repository
    7.  Expense repository
    8.  Habit repository
    9.  Time tracking and pomodoro
    10. Reports and dashboards
    11. Import / export
    12. Command line interface
    13. Demo data
    14. Entry point
"""

from __future__ import annotations

import argparse
import calendar
import collections
import contextlib
import csv
import datetime as dt
import decimal
import io
import json
import math
import os
import re
import shutil
import sqlite3
import statistics
import sys
import textwrap
import time
from dataclasses import dataclass, field, asdict
from typing import Any, Callable, Dict, Iterable, Iterator, List, Optional, Sequence, Tuple

APP_NAME = "LifeDesk"
APP_VERSION = "1.0.0"
DEFAULT_DB_PATH = os.path.join(os.path.expanduser("~"), ".lifedesk", "lifedesk.db")
SCHEMA_VERSION = 3
DATE_FMT = "%Y-%m-%d"
DATETIME_FMT = "%Y-%m-%d %H:%M:%S"

PRIORITIES = {1: "low", 2: "normal", 3: "high", 4: "urgent"}
PRIORITY_NAMES = {v: k for k, v in PRIORITIES.items()}
TASK_STATUSES = ("todo", "doing", "done", "cancelled")
HABIT_FREQUENCIES = ("daily", "weekdays", "weekly")
DEFAULT_CATEGORIES = (
    "food", "transport", "housing", "utilities", "health",
    "entertainment", "shopping", "education", "travel", "other",
)
WEEKDAYS = ("monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday")


# ============================================================================
# 1. UTILITIES
# ============================================================================

class LifeDeskError(Exception):
    """Base class for all application specific errors."""


class ValidationError(LifeDeskError):
    """Raised when user supplied data is invalid."""


class NotFoundError(LifeDeskError):
    """Raised when a requested record does not exist."""


# ---------------------------------------------------------------------------
# Clock (injectable so tests can freeze time)
# ---------------------------------------------------------------------------

class Clock:
    """A tiny wrapper around the system clock that can be frozen for tests."""

    def __init__(self, fixed: Optional[dt.datetime] = None) -> None:
        self._fixed = fixed

    def now(self) -> dt.datetime:
        if self._fixed is not None:
            return self._fixed
        return dt.datetime.now().replace(microsecond=0)

    def today(self) -> dt.date:
        return self.now().date()

    def freeze(self, value: dt.datetime) -> None:
        self._fixed = value

    def unfreeze(self) -> None:
        self._fixed = None

    def advance(self, **kwargs: float) -> None:
        self._fixed = self.now() + dt.timedelta(**kwargs)


CLOCK = Clock()


def now() -> dt.datetime:
    return CLOCK.now()


def today() -> dt.date:
    return CLOCK.today()


def now_str() -> str:
    return now().strftime(DATETIME_FMT)


def today_str() -> str:
    return today().strftime(DATE_FMT)


# ---------------------------------------------------------------------------
# Terminal colours
# ---------------------------------------------------------------------------

_ANSI = {
    "reset": "\033[0m", "bold": "\033[1m", "dim": "\033[2m", "underline": "\033[4m",
    "red": "\033[31m", "green": "\033[32m", "yellow": "\033[33m", "blue": "\033[34m",
    "magenta": "\033[35m", "cyan": "\033[36m", "gray": "\033[90m",
}
_COLOR_ENABLED = bool(getattr(sys.stdout, "isatty", lambda: False)()) and "NO_COLOR" not in os.environ


def set_color(enabled: bool) -> None:
    """Globally enable or disable ANSI colour output."""
    global _COLOR_ENABLED
    _COLOR_ENABLED = bool(enabled)


def paint(text: Any, *styles: str) -> str:
    """Wrap *text* in ANSI styles when colours are enabled."""
    text = str(text)
    if not _COLOR_ENABLED or not styles:
        return text
    prefix = "".join(_ANSI.get(s, "") for s in styles)
    return f"{prefix}{text}{_ANSI['reset']}"


def strip_ansi(text: str) -> str:
    return re.sub(r"\x1b\[[0-9;]*m", "", text)


def visible_len(text: str) -> int:
    return len(strip_ansi(text))


# ---------------------------------------------------------------------------
# Dates
# ---------------------------------------------------------------------------

def add_months(day: dt.date, months: int) -> dt.date:
    """Add (or subtract) calendar months, clamping the day to the month length."""
    index = day.year * 12 + (day.month - 1) + months
    year, month = divmod(index, 12)
    month += 1
    last = calendar.monthrange(year, month)[1]
    return dt.date(year, month, min(day.day, last))


def end_of_month(day: dt.date) -> dt.date:
    return dt.date(day.year, day.month, calendar.monthrange(day.year, day.month)[1])


def start_of_week(day: dt.date) -> dt.date:
    """Monday of the week containing *day*."""
    return day - dt.timedelta(days=day.weekday())


def month_bounds(year: int, month: int) -> Tuple[dt.date, dt.date]:
    first = dt.date(year, month, 1)
    return first, end_of_month(first)


def date_range(start: dt.date, end: dt.date) -> Iterator[dt.date]:
    """Yield every date from *start* to *end* inclusive."""
    current = start
    while current <= end:
        yield current
        current += dt.timedelta(days=1)


def parse_date(text: str, ref: Optional[dt.date] = None) -> dt.date:
    """
    Parse a human friendly date.

    Supported forms: today, tomorrow, yesterday, +3d, +2w, +1m, -4d, eom,
    monday / mon / next friday, YYYY-MM-DD, MM-DD.
    """
    ref = ref or today()
    raw = (text or "").strip().lower()
    if not raw:
        raise ValidationError("A date is required.")
    if raw in ("today", "tod"):
        return ref
    if raw in ("tomorrow", "tom"):
        return ref + dt.timedelta(days=1)
    if raw == "yesterday":
        return ref - dt.timedelta(days=1)
    if raw == "eom":
        return end_of_month(ref)
    match = re.fullmatch(r"([+-]?)(\d+)([dwm])", raw)
    if match:
        sign, number, unit = match.groups()
        amount = int(number) * (-1 if sign == "-" else 1)
        if unit == "d":
            return ref + dt.timedelta(days=amount)
        if unit == "w":
            return ref + dt.timedelta(weeks=amount)
        return add_months(ref, amount)
    match = re.fullmatch(r"(?:next\s+)?([a-z]{3,9})", raw)
    if match:
        word = match.group(1)
        for index, name in enumerate(WEEKDAYS):
            if name.startswith(word):
                ahead = (index - ref.weekday()) % 7
                return ref + dt.timedelta(days=ahead or 7)
    match = re.fullmatch(r"(\d{4})-(\d{1,2})-(\d{1,2})", raw)
    if match:
        try:
            return dt.date(*(int(g) for g in match.groups()))
        except ValueError as exc:
            raise ValidationError(f"Invalid date: {text!r} ({exc})") from exc
    match = re.fullmatch(r"(\d{1,2})-(\d{1,2})", raw)
    if match:
        try:
            return dt.date(ref.year, int(match.group(1)), int(match.group(2)))
        except ValueError as exc:
            raise ValidationError(f"Invalid date: {text!r} ({exc})") from exc
    raise ValidationError(f"Could not understand the date {text!r}.")


def parse_datetime(text: str) -> dt.datetime:
    """Parse the timestamps stored in the database."""
    try:
        return dt.datetime.strptime(text, DATETIME_FMT)
    except (TypeError, ValueError) as exc:
        raise ValidationError(f"Invalid timestamp: {text!r}") from exc


def relative_date(day: Optional[dt.date], ref: Optional[dt.date] = None) -> str:
    """Describe *day* relative to today, e.g. 'tomorrow' or '3d overdue'."""
    if day is None:
        return "no date"
    ref = ref or today()
    delta = (day - ref).days
    if delta == 0:
        return "today"
    if delta == 1:
        return "tomorrow"
    if delta == -1:
        return "yesterday"
    if delta > 1:
        return f"in {delta}d"
    return f"{-delta}d overdue"


def human_duration(seconds: float) -> str:
    """Format seconds as '1h 05m' / '12m' / '45s'."""
    seconds = int(max(0, round(seconds)))
    hours, rest = divmod(seconds, 3600)
    minutes, secs = divmod(rest, 60)
    if hours:
        return f"{hours}h {minutes:02d}m"
    if minutes:
        return f"{minutes}m"
    return f"{secs}s"


# ---------------------------------------------------------------------------
# Money
# ---------------------------------------------------------------------------

def parse_money(text: Any) -> int:
    """Convert '12.5', '$1,200.99' or 12 into integer cents."""
    cleaned = str(text).replace(",", "").replace("$", "").strip()
    if not cleaned:
        raise ValidationError("An amount is required.")
    try:
        value = decimal.Decimal(cleaned)
    except decimal.InvalidOperation as exc:
        raise ValidationError(f"Invalid amount: {text!r}") from exc
    if not value.is_finite():
        raise ValidationError(f"Invalid amount: {text!r}")
    cents = (value * 100).quantize(decimal.Decimal("1"), rounding=decimal.ROUND_HALF_UP)
    return int(cents)


def format_money(cents: int, symbol: str = "$") -> str:
    sign = "-" if cents < 0 else ""
    cents = abs(int(cents))
    return f"{sign}{symbol}{cents // 100:,}.{cents % 100:02d}"


# ---------------------------------------------------------------------------
# Text helpers
# ---------------------------------------------------------------------------

def truncate(text: str, width: int, ellipsis: str = "...") -> str:
    text = str(text).replace("\n", " ")
    if len(text) <= width:
        return text
    if width <= len(ellipsis):
        return text[:width]
    return text[: width - len(ellipsis)] + ellipsis


def pluralize(count: int, singular: str, plural: Optional[str] = None) -> str:
    word = singular if count == 1 else (plural or singular + "s")
    return f"{count} {word}"


def slugify(text: str) -> str:
    slug = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return slug or "untitled"


def parse_tags(value: Any) -> List[str]:
    """Normalise tags from 'a,b', '#a #b' or a list into a sorted unique list."""
    if value is None:
        return []
    if isinstance(value, str):
        parts = re.split(r"[,\s]+", value)
    else:
        parts = list(value)
    tags = set()
    for part in parts:
        tag = str(part).strip().lstrip("#").lower()
        if not tag:
            continue
        if not re.fullmatch(r"[a-z0-9_\-]+", tag):
            raise ValidationError(f"Invalid tag {part!r}: use letters, digits, '-' or '_'.")
        tags.add(tag)
    return sorted(tags)


def clamp(value: float, low: float, high: float) -> float:
    return max(low, min(high, value))


def chunked(items: Sequence[Any], size: int) -> Iterator[Sequence[Any]]:
    for start in range(0, len(items), size):
        yield items[start:start + size]


def require_text(value: Optional[str], label: str, max_len: int = 200) -> str:
    value = (value or "").strip()
    if not value:
        raise ValidationError(f"{label} must not be empty.")
    if len(value) > max_len:
        raise ValidationError(f"{label} is too long (max {max_len} characters).")
    return value


# ---------------------------------------------------------------------------
# Tables and charts
# ---------------------------------------------------------------------------

def pad_cell(text: str, width: int, align: str = "left") -> str:
    gap = max(0, width - visible_len(text))
    if align == "right":
        return " " * gap + text
    if align == "center":
        left = gap // 2
        return " " * left + text + " " * (gap - left)
    return text + " " * gap


def render_table(
    headers: Sequence[str],
    rows: Sequence[Sequence[Any]],
    aligns: Optional[Sequence[str]] = None,
    max_col: int = 48,
    title: Optional[str] = None,
    empty: str = "(nothing to show)",
) -> str:
    """Render rows as a simple unicode table."""
    if not rows:
        return empty
    aligns = list(aligns) if aligns else ["left"] * len(headers)
    cooked: List[List[str]] = []
    for row in rows:
        cells = []
        for cell in row:
            text = "" if cell is None else str(cell)
            cells.append(text if "\x1b" in text else truncate(text, max_col))
        cooked.append(cells)
    widths = [visible_len(h) for h in headers]
    for cells in cooked:
        for index, cell in enumerate(cells):
            widths[index] = max(widths[index], visible_len(cell))
    lines: List[str] = []
    if title:
        lines.append(paint(title, "bold"))
    head = "  ".join(pad_cell(paint(h, "bold"), widths[i], aligns[i]) for i, h in enumerate(headers))
    lines.append(head)
    lines.append("  ".join("-" * w for w in widths))
    for cells in cooked:
        lines.append("  ".join(pad_cell(c, widths[i], aligns[i]) for i, c in enumerate(cells)))
    return "\n".join(lines)


def bar_chart(
    items: Sequence[Tuple[str, float]],
    width: int = 32,
    formatter: Callable[[float], str] = lambda v: f"{v:g}",
    color: str = "cyan",
) -> str:
    """Horizontal bar chart made of block characters."""
    if not items:
        return "(no data)"
    label_width = max(len(str(label)) for label, _ in items)
    top = max((value for _, value in items), default=0)
    lines = []
    for label, value in items:
        length = 0 if top <= 0 else int(round(width * value / top))
        if value > 0 and length == 0:
            length = 1
        bar = paint("█" * length, color)
        lines.append(f"{str(label).ljust(label_width)} | {bar} {formatter(value)}")
    return "\n".join(lines)


SPARK_CHARS = "▁▂▃▄▅▆▇█"


def sparkline(values: Sequence[float]) -> str:
    """Compact one line chart such as ▁▃▅█."""
    if not values:
        return ""
    low, high = min(values), max(values)
    if high == low:
        return SPARK_CHARS[0] * len(values)
    steps = len(SPARK_CHARS) - 1
    return "".join(SPARK_CHARS[int(round((v - low) / (high - low) * steps))] for v in values)


def progress_bar(fraction: float, width: int = 20) -> str:
    fraction = clamp(fraction, 0.0, 1.0)
    filled = int(round(fraction * width))
    return "[" + "#" * filled + "-" * (width - filled) + f"] {fraction * 100:3.0f}%"


def boxed(title: str, body: str) -> str:
    """Draw a simple box around a block of text."""
    lines = body.splitlines() or [""]
    width = max([visible_len(title) + 2] + [visible_len(line) for line in lines])
    top = "+-" + title + " " + "-" * (width - visible_len(title) - 1) + "+"
    out = [top]
    for line in lines:
        out.append("| " + pad_cell(line, width) + " |")
    out.append("+" + "-" * (width + 2) + "+")
    return "\n".join(out)


# ============================================================================
# 2. DATABASE LAYER
# ============================================================================

MIGRATIONS: Dict[int, List[str]] = {
    1: [
        """CREATE TABLE settings (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL
        )""",
        """CREATE TABLE projects (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL UNIQUE COLLATE NOCASE,
            color TEXT NOT NULL DEFAULT 'blue',
            archived INTEGER NOT NULL DEFAULT 0,
            created_at TEXT NOT NULL
        )""",
        """CREATE TABLE tasks (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            title TEXT NOT NULL,
            description TEXT NOT NULL DEFAULT '',
            status TEXT NOT NULL DEFAULT 'todo',
            priority INTEGER NOT NULL DEFAULT 2,
            due_date TEXT,
            created_at TEXT NOT NULL,
            completed_at TEXT,
            project_id INTEGER REFERENCES projects(id) ON DELETE SET NULL,
            recurrence TEXT
        )""",
        """CREATE TABLE tags (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL UNIQUE COLLATE NOCASE
        )""",
        """CREATE TABLE task_tags (
            task_id INTEGER NOT NULL REFERENCES tasks(id) ON DELETE CASCADE,
            tag_id INTEGER NOT NULL REFERENCES tags(id) ON DELETE CASCADE,
            PRIMARY KEY (task_id, tag_id)
        )""",
    ],
    2: [
        """CREATE TABLE notes (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            title TEXT NOT NULL UNIQUE COLLATE NOCASE,
            body TEXT NOT NULL DEFAULT '',
            pinned INTEGER NOT NULL DEFAULT 0,
            created_at TEXT NOT NULL,
            updated_at TEXT NOT NULL
        )""",
        """CREATE TABLE note_tags (
            note_id INTEGER NOT NULL REFERENCES notes(id) ON DELETE CASCADE,
            tag_id INTEGER NOT NULL REFERENCES tags(id) ON DELETE CASCADE,
            PRIMARY KEY (note_id, tag_id)
        )""",
        """CREATE TABLE expenses (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            amount_cents INTEGER NOT NULL,
            category TEXT NOT NULL,
            description TEXT NOT NULL DEFAULT '',
            date TEXT NOT NULL,
            payment_method TEXT NOT NULL DEFAULT 'card'
        )""",
        """CREATE TABLE budgets (
            category TEXT PRIMARY KEY COLLATE NOCASE,
            monthly_cents INTEGER NOT NULL
        )""",
    ],
    3: [
        """CREATE TABLE habits (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL UNIQUE COLLATE NOCASE,
            description TEXT NOT NULL DEFAULT '',
            frequency TEXT NOT NULL DEFAULT 'daily',
            target INTEGER NOT NULL DEFAULT 1,
            created_at TEXT NOT NULL,
            archived INTEGER NOT NULL DEFAULT 0
        )""",
        """CREATE TABLE habit_logs (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            habit_id INTEGER NOT NULL REFERENCES habits(id) ON DELETE CASCADE,
            date TEXT NOT NULL,
            count INTEGER NOT NULL DEFAULT 1,
            UNIQUE (habit_id, date)
        )""",
        """CREATE TABLE time_entries (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            task_id INTEGER REFERENCES tasks(id) ON DELETE SET NULL,
            started_at TEXT NOT NULL,
            ended_at TEXT,
            note TEXT NOT NULL DEFAULT ''
        )""",
        "CREATE INDEX idx_tasks_status ON tasks(status)",
        "CREATE INDEX idx_tasks_due ON tasks(due_date)",
        "CREATE INDEX idx_expenses_date ON expenses(date)",
        "CREATE INDEX idx_expenses_category ON expenses(category)",
        "CREATE INDEX idx_habit_logs_date ON habit_logs(date)",
        "CREATE INDEX idx_time_started ON time_entries(started_at)",
    ],
}


class Database:
    """Thin wrapper around sqlite3 with migrations and nested transactions."""

    def __init__(self, path: str = ":memory:") -> None:
        self.path = path
        if path != ":memory:":
            folder = os.path.dirname(os.path.abspath(path))
            os.makedirs(folder, exist_ok=True)
        self.conn = sqlite3.connect(path)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA foreign_keys = ON")
        self._depth = 0
        self.migrate()

    # -- schema -------------------------------------------------------------
    def schema_version(self) -> int:
        return int(self.conn.execute("PRAGMA user_version").fetchone()[0])

    def migrate(self) -> None:
        current = self.schema_version()
        for version in sorted(MIGRATIONS):
            if version <= current:
                continue
            with self.transaction():
                for statement in MIGRATIONS[version]:
                    self.conn.execute(statement)
            self.conn.execute(f"PRAGMA user_version = {int(version)}")
            self.conn.commit()

    # -- transactions -------------------------------------------------------
    @contextlib.contextmanager
    def transaction(self) -> Iterator[sqlite3.Connection]:
        """Nested-safe transaction: only the outermost block commits."""
        self._depth += 1
        try:
            yield self.conn
        except BaseException:
            self._depth -= 1
            if self._depth == 0:
                self.conn.rollback()
            raise
        else:
            self._depth -= 1
            if self._depth == 0:
                self.conn.commit()

    # -- query helpers --------------------------------------------------------
    def execute(self, sql: str, params: Sequence[Any] = ()) -> sqlite3.Cursor:
        cursor = self.conn.execute(sql, tuple(params))
        if self._depth == 0:
            self.conn.commit()
        return cursor

    def insert(self, sql: str, params: Sequence[Any] = ()) -> int:
        cursor = self.execute(sql, params)
        return int(cursor.lastrowid)

    def query(self, sql: str, params: Sequence[Any] = ()) -> List[sqlite3.Row]:
        return list(self.conn.execute(sql, tuple(params)).fetchall())

    def query_one(self, sql: str, params: Sequence[Any] = ()) -> Optional[sqlite3.Row]:
        return self.conn.execute(sql, tuple(params)).fetchone()

    def scalar(self, sql: str, params: Sequence[Any] = (), default: Any = None) -> Any:
        row = self.query_one(sql, params)
        if row is None or row[0] is None:
            return default
        return row[0]

    # -- maintenance --------------------------------------------------------
    def table_counts(self) -> Dict[str, int]:
        names = [r["name"] for r in self.query(
            "SELECT name FROM sqlite_master WHERE type='table' AND name NOT LIKE 'sqlite_%' ORDER BY name")]
        return {name: int(self.scalar(f"SELECT COUNT(*) FROM {name}", default=0)) for name in names}

    def backup(self, destination: str) -> str:
        """Copy the database to *destination* using the sqlite backup API."""
        target = sqlite3.connect(destination)
        try:
            self.conn.backup(target)
        finally:
            target.close()
        return destination

    def vacuum(self) -> None:
        self.conn.commit()
        self.conn.execute("VACUUM")

    def close(self) -> None:
        self.conn.close()


# ============================================================================
# 3. DATA MODELS
# ============================================================================

@dataclass
class Project:
    id: int
    name: str
    color: str
    archived: bool
    created_at: str

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "Project":
        return cls(row["id"], row["name"], row["color"], bool(row["archived"]), row["created_at"])


@dataclass
class Task:
    id: int
    title: str
    description: str
    status: str
    priority: int
    due_date: Optional[str]
    created_at: str
    completed_at: Optional[str]
    project_id: Optional[int]
    recurrence: Optional[str]
    tags: List[str] = field(default_factory=list)
    project_name: Optional[str] = None

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "Task":
        keys = row.keys()
        return cls(
            id=row["id"], title=row["title"], description=row["description"],
            status=row["status"], priority=row["priority"], due_date=row["due_date"],
            created_at=row["created_at"], completed_at=row["completed_at"],
            project_id=row["project_id"], recurrence=row["recurrence"],
            project_name=row["project_name"] if "project_name" in keys else None,
        )

    @property
    def due(self) -> Optional[dt.date]:
        return dt.datetime.strptime(self.due_date, DATE_FMT).date() if self.due_date else None

    @property
    def is_open(self) -> bool:
        return self.status in ("todo", "doing")

    def is_overdue(self, ref: Optional[dt.date] = None) -> bool:
        ref = ref or today()
        return self.is_open and self.due is not None and self.due < ref

    @property
    def priority_name(self) -> str:
        return PRIORITIES.get(self.priority, str(self.priority))


@dataclass
class Note:
    id: int
    title: str
    body: str
    pinned: bool
    created_at: str
    updated_at: str
    tags: List[str] = field(default_factory=list)

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "Note":
        return cls(row["id"], row["title"], row["body"], bool(row["pinned"]),
                   row["created_at"], row["updated_at"])

    @property
    def word_count(self) -> int:
        return len(re.findall(r"\w+", self.body))

    @property
    def links(self) -> List[str]:
        """Titles referenced as [[Title]] inside the body."""
        found = re.findall(r"\[\[([^\[\]]+)\]\]", self.body)
        seen: List[str] = []
        for title in (t.strip() for t in found):
            if title and title.lower() not in [s.lower() for s in seen]:
                seen.append(title)
        return seen


@dataclass
class Expense:
    id: int
    amount_cents: int
    category: str
    description: str
    date: str
    payment_method: str

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "Expense":
        return cls(row["id"], row["amount_cents"], row["category"], row["description"],
                   row["date"], row["payment_method"])

    @property
    def day(self) -> dt.date:
        return dt.datetime.strptime(self.date, DATE_FMT).date()


@dataclass
class Budget:
    category: str
    monthly_cents: int


@dataclass
class Habit:
    id: int
    name: str
    description: str
    frequency: str
    target: int
    created_at: str
    archived: bool

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "Habit":
        return cls(row["id"], row["name"], row["description"], row["frequency"],
                   row["target"], row["created_at"], bool(row["archived"]))

    @property
    def created_day(self) -> dt.date:
        return dt.datetime.strptime(self.created_at, DATETIME_FMT).date()


@dataclass
class TimeEntry:
    id: int
    task_id: Optional[int]
    started_at: str
    ended_at: Optional[str]
    note: str

    @classmethod
    def from_row(cls, row: sqlite3.Row) -> "TimeEntry":
        return cls(row["id"], row["task_id"], row["started_at"], row["ended_at"], row["note"])

    @property
    def running(self) -> bool:
        return self.ended_at is None

    @property
    def seconds(self) -> int:
        start = parse_datetime(self.started_at)
        end = parse_datetime(self.ended_at) if self.ended_at else now()
        return max(0, int((end - start).total_seconds()))


# ============================================================================
# 4. TAG STORE, SETTINGS, PROJECTS
# ============================================================================

class TagStore:
    """Manages the many-to-many relation between items and shared tags."""

    def __init__(self, db: Database, link_table: str, fk: str) -> None:
        self.db = db
        self.link_table = link_table
        self.fk = fk

    def set(self, item_id: int, tags: Any) -> List[str]:
        cleaned = parse_tags(tags)
        with self.db.transaction():
            self.db.execute(f"DELETE FROM {self.link_table} WHERE {self.fk} = ?", (item_id,))
            for name in cleaned:
                self.db.execute("INSERT OR IGNORE INTO tags(name) VALUES (?)", (name,))
                tag_id = self.db.scalar("SELECT id FROM tags WHERE name = ?", (name,))
                self.db.execute(
                    f"INSERT OR IGNORE INTO {self.link_table}({self.fk}, tag_id) VALUES (?, ?)",
                    (item_id, tag_id))
        return cleaned

    def add(self, item_id: int, tags: Any) -> List[str]:
        merged = sorted(set(self.get(item_id)) | set(parse_tags(tags)))
        return self.set(item_id, merged)

    def remove(self, item_id: int, tags: Any) -> List[str]:
        drop = set(parse_tags(tags))
        return self.set(item_id, [t for t in self.get(item_id) if t not in drop])

    def get(self, item_id: int) -> List[str]:
        rows = self.db.query(
            f"SELECT t.name FROM tags t JOIN {self.link_table} l ON l.tag_id = t.id "
            f"WHERE l.{self.fk} = ? ORDER BY t.name", (item_id,))
        return [r["name"] for r in rows]

    def get_many(self, ids: Sequence[int]) -> Dict[int, List[str]]:
        result: Dict[int, List[str]] = {i: [] for i in ids}
        for group in chunked(list(ids), 500):
            marks = ",".join("?" for _ in group)
            rows = self.db.query(
                f"SELECT l.{self.fk} AS item, t.name AS name FROM {self.link_table} l "
                f"JOIN tags t ON t.id = l.tag_id WHERE l.{self.fk} IN ({marks}) ORDER BY t.name",
                list(group))
            for row in rows:
                result[row["item"]].append(row["name"])
        return result

    def counts(self) -> List[Tuple[str, int]]:
        rows = self.db.query(
            f"SELECT t.name AS name, COUNT(*) AS n FROM tags t JOIN {self.link_table} l "
            f"ON l.tag_id = t.id GROUP BY t.name ORDER BY n DESC, t.name")
        return [(r["name"], r["n"]) for r in rows]

    def item_ids(self, tag: str) -> List[int]:
        name = parse_tags(tag)[0]
        rows = self.db.query(
            f"SELECT l.{self.fk} AS item FROM {self.link_table} l JOIN tags t ON t.id = l.tag_id "
            f"WHERE t.name = ?", (name,))
        return [r["item"] for r in rows]


class SettingsRepo:
    """Key/value application settings with typed accessors."""

    DEFAULTS = {
        "currency": "$",
        "pomodoro_minutes": "25",
        "break_minutes": "5",
        "week_starts": "monday",
        "habit_grace_days": "0",
    }

    def __init__(self, db: Database) -> None:
        self.db = db

    def get(self, key: str, default: Optional[str] = None) -> Optional[str]:
        value = self.db.scalar("SELECT value FROM settings WHERE key = ?", (key,))
        if value is not None:
            return value
        return self.DEFAULTS.get(key, default)

    def get_int(self, key: str, default: int = 0) -> int:
        try:
            return int(self.get(key, str(default)))
        except (TypeError, ValueError):
            return default

    def set(self, key: str, value: Any) -> None:
        key = require_text(key, "Setting name", 50)
        self.db.execute(
            "INSERT INTO settings(key, value) VALUES (?, ?) "
            "ON CONFLICT(key) DO UPDATE SET value = excluded.value", (key, str(value)))

    def delete(self, key: str) -> bool:
        return self.db.execute("DELETE FROM settings WHERE key = ?", (key,)).rowcount > 0

    def all(self) -> Dict[str, str]:
        merged = dict(self.DEFAULTS)
        for row in self.db.query("SELECT key, value FROM settings ORDER BY key"):
            merged[row["key"]] = row["value"]
        return dict(sorted(merged.items()))


class ProjectRepo:
    """Projects group tasks together."""

    COLORS = ("blue", "green", "red", "yellow", "magenta", "cyan", "gray")

    def __init__(self, db: Database) -> None:
        self.db = db

    def add(self, name: str, color: str = "blue") -> Project:
        name = require_text(name, "Project name", 60)
        if color not in self.COLORS:
            raise ValidationError(f"Unknown colour {color!r}. Choose from: {', '.join(self.COLORS)}")
        if self.db.query_one("SELECT 1 FROM projects WHERE name = ?", (name,)):
            raise ValidationError(f"Project {name!r} already exists.")
        new_id = self.db.insert(
            "INSERT INTO projects(name, color, created_at) VALUES (?, ?, ?)", (name, color, now_str()))
        return self.get(new_id)

    def get(self, ident: Any) -> Project:
        """Fetch by numeric id or by (case-insensitive) name."""
        if isinstance(ident, int) or (isinstance(ident, str) and ident.isdigit()):
            row = self.db.query_one("SELECT * FROM projects WHERE id = ?", (int(ident),))
        else:
            row = self.db.query_one("SELECT * FROM projects WHERE name = ?", (str(ident).strip(),))
        if row is None:
            raise NotFoundError(f"Project {ident!r} not found.")
        return Project.from_row(row)

    def get_or_create(self, name: str) -> Project:
        try:
            return self.get(name)
        except NotFoundError:
            return self.add(name)

    def list(self, include_archived: bool = False) -> List[Project]:
        sql = "SELECT * FROM projects"
        if not include_archived:
            sql += " WHERE archived = 0"
        return [Project.from_row(r) for r in self.db.query(sql + " ORDER BY name")]

    def rename(self, ident: Any, new_name: str) -> Project:
        project = self.get(ident)
        new_name = require_text(new_name, "Project name", 60)
        self.db.execute("UPDATE projects SET name = ? WHERE id = ?", (new_name, project.id))
        return self.get(project.id)

    def archive(self, ident: Any, archived: bool = True) -> Project:
        project = self.get(ident)
        self.db.execute("UPDATE projects SET archived = ? WHERE id = ?", (int(archived), project.id))
        return self.get(project.id)

    def delete(self, ident: Any) -> None:
        project = self.get(ident)
        self.db.execute("DELETE FROM projects WHERE id = ?", (project.id,))

    def progress(self, ident: Any) -> Dict[str, Any]:
        """Task completion statistics for a project."""
        project = self.get(ident)
        rows = self.db.query(
            "SELECT status, COUNT(*) AS n FROM tasks WHERE project_id = ? GROUP BY status", (project.id,))
        counts = {s: 0 for s in TASK_STATUSES}
        for row in rows:
            counts[row["status"]] = row["n"]
        active = counts["todo"] + counts["doing"] + counts["done"]
        fraction = counts["done"] / active if active else 0.0
        return {"project": project, "counts": counts, "fraction": fraction}


# ============================================================================
# 5. TASK REPOSITORY
# ============================================================================

def parse_priority(value: Any) -> int:
    """Accept 1-4, 'low', 'normal', 'high', 'urgent' (or unique prefixes)."""
    if isinstance(value, int):
        if value in PRIORITIES:
            return value
        raise ValidationError("Priority must be between 1 and 4.")
    text = str(value).strip().lower()
    if text.isdigit():
        return parse_priority(int(text))
    matches = [num for name, num in PRIORITY_NAMES.items() if name.startswith(text)] if text else []
    if len(matches) == 1:
        return matches[0]
    raise ValidationError(f"Unknown priority {value!r}. Use low, normal, high or urgent.")


def parse_recurrence(text: Optional[str]) -> Optional[Tuple[int, str]]:
    """
    Parse a recurrence rule into (interval, unit).

    Accepted: daily, weekly, monthly, yearly, every:3d, every:2w, every:6m.
    """
    if not text:
        return None
    raw = text.strip().lower()
    named = {"daily": (1, "d"), "weekly": (1, "w"), "monthly": (1, "m"), "yearly": (12, "m")}
    if raw in named:
        return named[raw]
    match = re.fullmatch(r"every:(\d+)([dwm])", raw)
    if match and int(match.group(1)) > 0:
        return int(match.group(1)), match.group(2)
    raise ValidationError(f"Invalid recurrence {text!r}. Try daily, weekly, monthly or every:3d.")


def next_occurrence(base: dt.date, rule: str) -> dt.date:
    parsed = parse_recurrence(rule)
    if parsed is None:
        raise ValidationError("No recurrence rule.")
    amount, unit = parsed
    if unit == "d":
        return base + dt.timedelta(days=amount)
    if unit == "w":
        return base + dt.timedelta(weeks=amount)
    return add_months(base, amount)


class TaskRepo:
    """Create, query and update tasks."""

    SORTS = {
        "due": "(t.due_date IS NULL), t.due_date, t.priority DESC, t.id",
        "priority": "t.priority DESC, (t.due_date IS NULL), t.due_date, t.id",
        "created": "t.created_at DESC, t.id DESC",
        "id": "t.id",
        "title": "t.title COLLATE NOCASE, t.id",
    }

    BASE_SELECT = (
        "SELECT t.*, p.name AS project_name FROM tasks t "
        "LEFT JOIN projects p ON p.id = t.project_id"
    )

    def __init__(self, db: Database, projects: ProjectRepo) -> None:
        self.db = db
        self.projects = projects
        self.tags = TagStore(db, "task_tags", "task_id")

    # -- create -------------------------------------------------------------
    def add(
        self,
        title: str,
        description: str = "",
        priority: Any = 2,
        due: Optional[Any] = None,
        project: Optional[str] = None,
        tags: Any = (),
        recurrence: Optional[str] = None,
    ) -> Task:
        title = require_text(title, "Task title", 200)
        due_date = self._coerce_due(due)
        project_id = self.projects.get_or_create(project).id if project else None
        if recurrence:
            parse_recurrence(recurrence)
            if due_date is None:
                due_date = today_str()
        with self.db.transaction():
            new_id = self.db.insert(
                "INSERT INTO tasks(title, description, priority, due_date, created_at, project_id, recurrence) "
                "VALUES (?, ?, ?, ?, ?, ?, ?)",
                (title, description.strip(), parse_priority(priority), due_date, now_str(),
                 project_id, recurrence))
            self.tags.set(new_id, tags)
        return self.get(new_id)

    @staticmethod
    def _coerce_due(due: Optional[Any]) -> Optional[str]:
        if due in (None, ""):
            return None
        if isinstance(due, dt.date):
            return due.strftime(DATE_FMT)
        return parse_date(str(due)).strftime(DATE_FMT)

    # -- read ---------------------------------------------------------------
    def get(self, task_id: int) -> Task:
        row = self.db.query_one(self.BASE_SELECT + " WHERE t.id = ?", (int(task_id),))
        if row is None:
            raise NotFoundError(f"Task #{task_id} not found.")
        task = Task.from_row(row)
        task.tags = self.tags.get(task.id)
        return task

    def list(
        self,
        status: Optional[Sequence[str]] = None,
        project: Optional[str] = None,
        tag: Optional[str] = None,
        min_priority: Optional[int] = None,
        due_before: Optional[dt.date] = None,
        due_on: Optional[dt.date] = None,
        text: Optional[str] = None,
        overdue: bool = False,
        sort: str = "due",
        limit: Optional[int] = None,
    ) -> List[Task]:
        clauses: List[str] = []
        params: List[Any] = []
        statuses = list(status) if status else ["todo", "doing"]
        if statuses != ["*"]:
            for item in statuses:
                if item not in TASK_STATUSES:
                    raise ValidationError(f"Unknown status {item!r}.")
            clauses.append("t.status IN (%s)" % ",".join("?" for _ in statuses))
            params.extend(statuses)
        if project:
            clauses.append("t.project_id = ?")
            params.append(self.projects.get(project).id)
        if tag:
            ids = self.tags.item_ids(tag)
            if not ids:
                return []
            clauses.append("t.id IN (%s)" % ",".join("?" for _ in ids))
            params.extend(ids)
        if min_priority:
            clauses.append("t.priority >= ?")
            params.append(parse_priority(min_priority))
        if due_before:
            clauses.append("t.due_date IS NOT NULL AND t.due_date <= ?")
            params.append(due_before.strftime(DATE_FMT))
        if due_on:
            clauses.append("t.due_date = ?")
            params.append(due_on.strftime(DATE_FMT))
        if overdue:
            clauses.append("t.status IN ('todo', 'doing') AND t.due_date IS NOT NULL AND t.due_date < ?")
            params.append(today_str())
        if text:
            clauses.append("(t.title LIKE ? OR t.description LIKE ?)")
            params.extend([f"%{text}%", f"%{text}%"])
        order = self.SORTS.get(sort)
        if order is None:
            raise ValidationError(f"Unknown sort {sort!r}. Choose from: {', '.join(self.SORTS)}")
        sql = self.BASE_SELECT
        if clauses:
            sql += " WHERE " + " AND ".join(clauses)
        sql += " ORDER BY " + order
        if limit:
            sql += f" LIMIT {int(limit)}"
        tasks = [Task.from_row(r) for r in self.db.query(sql, params)]
        tag_map = self.tags.get_many([t.id for t in tasks])
        for task in tasks:
            task.tags = tag_map.get(task.id, [])
        return tasks

    def search(self, text: str, include_done: bool = True) -> List[Task]:
        status = ["*"] if include_done else None
        return self.list(status=status, text=text, sort="created")

    # -- update -------------------------------------------------------------
    def update(self, task_id: int, **fields: Any) -> Task:
        task = self.get(task_id)
        allowed = {"title", "description", "priority", "due", "project", "tags", "recurrence", "status"}
        unknown = set(fields) - allowed
        if unknown:
            raise ValidationError(f"Cannot update: {', '.join(sorted(unknown))}")
        sets: List[str] = []
        params: List[Any] = []
        with self.db.transaction():
            if "title" in fields:
                sets.append("title = ?")
                params.append(require_text(fields["title"], "Task title", 200))
            if "description" in fields:
                sets.append("description = ?")
                params.append(str(fields["description"]).strip())
            if "priority" in fields:
                sets.append("priority = ?")
                params.append(parse_priority(fields["priority"]))
            if "due" in fields:
                sets.append("due_date = ?")
                params.append(self._coerce_due(fields["due"]))
            if "project" in fields:
                project = fields["project"]
                sets.append("project_id = ?")
                params.append(self.projects.get_or_create(project).id if project else None)
            if "recurrence" in fields:
                rule = fields["recurrence"] or None
                if rule:
                    parse_recurrence(rule)
                sets.append("recurrence = ?")
                params.append(rule)
            if "status" in fields:
                if fields["status"] not in TASK_STATUSES:
                    raise ValidationError(f"Unknown status {fields['status']!r}.")
                sets.append("status = ?")
                params.append(fields["status"])
                if fields["status"] in ("done", "cancelled"):
                    sets.append("completed_at = ?")
                    params.append(now_str())
                else:
                    sets.append("completed_at = NULL")
            if sets:
                self.db.execute(f"UPDATE tasks SET {', '.join(sets)} WHERE id = ?", params + [task.id])
            if "tags" in fields:
                self.tags.set(task.id, fields["tags"])
        return self.get(task.id)

    def start(self, task_id: int) -> Task:
        task = self.get(task_id)
        if task.status in ("done", "cancelled"):
            raise ValidationError(f"Task #{task_id} is already {task.status}.")
        return self.update(task_id, status="doing")

    def complete(self, task_id: int) -> Tuple[Task, Optional[Task]]:
        """Mark a task done; recurring tasks spawn their next occurrence."""
        task = self.get(task_id)
        if task.status == "done":
            raise ValidationError(f"Task #{task_id} is already done.")
        with self.db.transaction():
            done = self.update(task_id, status="done")
            follow_up: Optional[Task] = None
            if task.recurrence:
                base = task.due or today()
                if base < today():
                    base = today()
                follow_up = self.add(
                    task.title, task.description, task.priority,
                    next_occurrence(base, task.recurrence), task.project_name,
                    task.tags, task.recurrence)
        return done, follow_up

    def cancel(self, task_id: int) -> Task:
        return self.update(task_id, status="cancelled")

    def reopen(self, task_id: int) -> Task:
        return self.update(task_id, status="todo")

    def reschedule(self, task_id: int, due: Any) -> Task:
        return self.update(task_id, due=due)

    def delete(self, task_id: int) -> None:
        task = self.get(task_id)
        self.db.execute("DELETE FROM tasks WHERE id = ?", (task.id,))

    def bulk_complete(self, ids: Iterable[int]) -> List[Task]:
        finished: List[Task] = []
        with self.db.transaction():
            for task_id in ids:
                done, _ = self.complete(task_id)
                finished.append(done)
        return finished

    def postpone_overdue(self, days: int = 1) -> List[Task]:
        """Move every overdue task forward so that it is due `days` from today."""
        target = today() + dt.timedelta(days=days)
        moved: List[Task] = []
        with self.db.transaction():
            for task in self.list(overdue=True):
                moved.append(self.reschedule(task.id, target))
        return moved

    def purge_completed(self, older_than_days: int = 30) -> int:
        cutoff = (now() - dt.timedelta(days=older_than_days)).strftime(DATETIME_FMT)
        cursor = self.db.execute(
            "DELETE FROM tasks WHERE status IN ('done', 'cancelled') AND completed_at < ?", (cutoff,))
        return cursor.rowcount

    # -- analytics ----------------------------------------------------------
    def counts_by_status(self) -> Dict[str, int]:
        counts = {s: 0 for s in TASK_STATUSES}
        for row in self.db.query("SELECT status, COUNT(*) AS n FROM tasks GROUP BY status"):
            counts[row["status"]] = row["n"]
        return counts

    def due_today(self) -> List[Task]:
        return self.list(due_on=today(), sort="priority")

    def due_soon(self, days: int = 7) -> List[Task]:
        end = today() + dt.timedelta(days=days)
        start = today_str()
        return [t for t in self.list(due_before=end, sort="due") if t.due_date and t.due_date >= start]

    def completed_between(self, start: dt.date, end: dt.date) -> List[Task]:
        rows = self.db.query(
            self.BASE_SELECT + " WHERE t.status = 'done' AND substr(t.completed_at, 1, 10) BETWEEN ? AND ? "
            "ORDER BY t.completed_at", (start.strftime(DATE_FMT), end.strftime(DATE_FMT)))
        return [Task.from_row(r) for r in rows]

    def completion_by_day(self, days: int = 14) -> List[Tuple[dt.date, int]]:
        end = today()
        start = end - dt.timedelta(days=days - 1)
        counter: Dict[dt.date, int] = {d: 0 for d in date_range(start, end)}
        for task in self.completed_between(start, end):
            day = parse_datetime(task.completed_at).date()
            if day in counter:
                counter[day] += 1
        return sorted(counter.items())

    def average_completion_hours(self) -> Optional[float]:
        rows = self.db.query("SELECT created_at, completed_at FROM tasks WHERE status = 'done' AND completed_at IS NOT NULL")
        spans = [(parse_datetime(r["completed_at"]) - parse_datetime(r["created_at"])).total_seconds() / 3600
                 for r in rows]
        return statistics.mean(spans) if spans else None

    def priority_breakdown(self) -> Dict[str, int]:
        result = {name: 0 for name in PRIORITIES.values()}
        for row in self.db.query("SELECT priority, COUNT(*) AS n FROM tasks WHERE status IN ('todo','doing') GROUP BY priority"):
            result[PRIORITIES[row["priority"]]] = row["n"]
        return result


# -- presentation helpers for tasks -----------------------------------------

PRIORITY_COLORS = {1: "gray", 2: "reset", 3: "yellow", 4: "red"}
STATUS_ICONS = {"todo": "[ ]", "doing": "[~]", "done": "[x]", "cancelled": "[-]"}


def format_task_row(task: Task) -> List[str]:
    """One table row for a task: id, status, priority, title, due, project, tags."""
    due = ""
    if task.due:
        label = relative_date(task.due)
        due = paint(label, "red") if task.is_overdue() else label
    priority = paint(task.priority_name, PRIORITY_COLORS.get(task.priority, "reset"))
    title = paint(task.title, "dim") if task.status in ("done", "cancelled") else task.title
    tags = " ".join("#" + t for t in task.tags)
    recur = " (repeats)" if task.recurrence else ""
    return [str(task.id), STATUS_ICONS.get(task.status, "?"), priority, truncate(title, 44) + recur,
            due, task.project_name or "", tags]


def render_tasks(tasks: Sequence[Task], title: Optional[str] = None) -> str:
    rows = [format_task_row(t) for t in tasks]
    return render_table(["ID", "", "Prio", "Title", "Due", "Project", "Tags"], rows,
                        aligns=["right", "left", "left", "left", "left", "left", "left"],
                        title=title, empty="No tasks match.")


def render_task_detail(task: Task) -> str:
    lines = [
        paint(f"Task #{task.id}: {task.title}", "bold"),
        f"  Status:     {task.status}",
        f"  Priority:   {task.priority_name}",
        f"  Due:        {task.due_date or '-'} ({relative_date(task.due)})" if task.due else "  Due:        -",
        f"  Project:    {task.project_name or '-'}",
        f"  Tags:       {', '.join(task.tags) or '-'}",
        f"  Recurrence: {task.recurrence or '-'}",
        f"  Created:    {task.created_at}",
    ]
    if task.completed_at:
        lines.append(f"  Finished:   {task.completed_at}")
    if task.description:
        lines.append("  Notes:")
        lines.extend("    " + line for line in textwrap.wrap(task.description, 70))
    return "\n".join(lines)


# ============================================================================
# 6. NOTE REPOSITORY
# ============================================================================

class NoteRepo:
    """Notes with tags, pinning, ranked search and [[wiki link]] support."""

    def __init__(self, db: Database) -> None:
        self.db = db
        self.tags = TagStore(db, "note_tags", "note_id")

    def add(self, title: str, body: str = "", tags: Any = (), pinned: bool = False) -> Note:
        title = require_text(title, "Note title", 120)
        if self.db.query_one("SELECT 1 FROM notes WHERE title = ?", (title,)):
            raise ValidationError(f"A note titled {title!r} already exists.")
        stamp = now_str()
        with self.db.transaction():
            new_id = self.db.insert(
                "INSERT INTO notes(title, body, pinned, created_at, updated_at) VALUES (?, ?, ?, ?, ?)",
                (title, body, int(pinned), stamp, stamp))
            self.tags.set(new_id, tags)
        return self.get(new_id)

    def get(self, ident: Any) -> Note:
        """Fetch a note by numeric id or exact title (case-insensitive)."""
        if isinstance(ident, int) or (isinstance(ident, str) and ident.isdigit()):
            row = self.db.query_one("SELECT * FROM notes WHERE id = ?", (int(ident),))
        else:
            row = self.db.query_one("SELECT * FROM notes WHERE title = ?", (str(ident).strip(),))
        if row is None:
            raise NotFoundError(f"Note {ident!r} not found.")
        note = Note.from_row(row)
        note.tags = self.tags.get(note.id)
        return note

    def update(self, ident: Any, title: Optional[str] = None, body: Optional[str] = None,
               tags: Any = None, pinned: Optional[bool] = None) -> Note:
        note = self.get(ident)
        sets: List[str] = []
        params: List[Any] = []
        with self.db.transaction():
            if title is not None and title != note.title:
                new_title = require_text(title, "Note title", 120)
                clash = self.db.query_one("SELECT id FROM notes WHERE title = ? AND id != ?", (new_title, note.id))
                if clash:
                    raise ValidationError(f"A note titled {new_title!r} already exists.")
                sets.append("title = ?")
                params.append(new_title)
            if body is not None:
                sets.append("body = ?")
                params.append(body)
            if pinned is not None:
                sets.append("pinned = ?")
                params.append(int(pinned))
            if sets:
                sets.append("updated_at = ?")
                params.append(now_str())
                self.db.execute(f"UPDATE notes SET {', '.join(sets)} WHERE id = ?", params + [note.id])
            if tags is not None:
                self.tags.set(note.id, tags)
        return self.get(note.id)

    def append(self, ident: Any, text: str) -> Note:
        note = self.get(ident)
        separator = "\n" if note.body and not note.body.endswith("\n") else ""
        return self.update(note.id, body=note.body + separator + text)

    def pin(self, ident: Any, pinned: bool = True) -> Note:
        return self.update(ident, pinned=pinned)

    def delete(self, ident: Any) -> None:
        note = self.get(ident)
        self.db.execute("DELETE FROM notes WHERE id = ?", (note.id,))

    def list(self, tag: Optional[str] = None, pinned_only: bool = False,
             limit: Optional[int] = None) -> List[Note]:
        clauses: List[str] = []
        params: List[Any] = []
        if pinned_only:
            clauses.append("pinned = 1")
        if tag:
            ids = self.tags.item_ids(tag)
            if not ids:
                return []
            clauses.append("id IN (%s)" % ",".join("?" for _ in ids))
            params.extend(ids)
        sql = "SELECT * FROM notes"
        if clauses:
            sql += " WHERE " + " AND ".join(clauses)
        sql += " ORDER BY pinned DESC, updated_at DESC, id DESC"
        if limit:
            sql += f" LIMIT {int(limit)}"
        notes = [Note.from_row(r) for r in self.db.query(sql, params)]
        tag_map = self.tags.get_many([n.id for n in notes])
        for note in notes:
            note.tags = tag_map.get(note.id, [])
        return notes

    # -- search -------------------------------------------------------------
    def search(self, query: str, limit: int = 20) -> List[Tuple[Note, float]]:
        """Rank notes by how well they match every term in *query*."""
        terms = [t for t in re.findall(r"\w+", query.lower()) if t]
        if not terms:
            return []
        scored: List[Tuple[Note, float]] = []
        for note in self.list():
            title = note.title.lower()
            body = note.body.lower()
            tags = " ".join(note.tags)
            score = 0.0
            matched_all = True
            for term in terms:
                term_score = 0.0
                if term in title:
                    term_score += 5.0 + (2.0 if title.startswith(term) else 0.0)
                term_score += min(body.count(term), 10) * 1.0
                if term in tags:
                    term_score += 3.0
                if term_score == 0.0:
                    matched_all = False
                    break
                score += term_score
            if matched_all:
                if note.pinned:
                    score += 1.5
                scored.append((note, score))
        scored.sort(key=lambda pair: (-pair[1], pair[0].title.lower()))
        return scored[:limit]

    def snippet(self, note: Note, query: str, radius: int = 40) -> str:
        """A short excerpt of the body around the first matching term."""
        lowered = note.body.lower()
        for term in re.findall(r"\w+", query.lower()):
            index = lowered.find(term)
            if index >= 0:
                start = max(0, index - radius)
                end = min(len(note.body), index + len(term) + radius)
                text = note.body[start:end].replace("\n", " ")
                return ("..." if start else "") + text + ("..." if end < len(note.body) else "")
        return truncate(note.body, radius * 2)

    # -- link graph -------------------------------------------------------------
    def backlinks(self, ident: Any) -> List[Note]:
        target = self.get(ident)
        found = []
        for note in self.list():
            if note.id != target.id and target.title.lower() in [l.lower() for l in note.links]:
                found.append(note)
        return found

    def link_graph(self) -> Dict[str, List[str]]:
        return {note.title: note.links for note in self.list()}

    def broken_links(self) -> List[Tuple[str, str]]:
        """(note title, missing target) pairs for links that point nowhere."""
        titles = {note.title.lower() for note in self.list()}
        broken: List[Tuple[str, str]] = []
        for title, links in self.link_graph().items():
            for link in links:
                if link.lower() not in titles:
                    broken.append((title, link))
        return broken

    def orphans(self) -> List[Note]:
        """Notes that are not linked from anywhere and link to nothing."""
        graph = self.link_graph()
        linked = {l.lower() for links in graph.values() for l in links}
        return [n for n in self.list() if not n.links and n.title.lower() not in linked]

    def stats(self) -> Dict[str, Any]:
        notes = self.list()
        words = [n.word_count for n in notes]
        return {
            "count": len(notes),
            "pinned": sum(1 for n in notes if n.pinned),
            "total_words": sum(words),
            "average_words": statistics.mean(words) if words else 0.0,
            "longest": max(notes, key=lambda n: n.word_count).title if notes else None,
            "tags": self.tags.counts(),
        }


def render_note(note: Note, backlinks: Sequence[Note] = ()) -> str:
    pin = " (pinned)" if note.pinned else ""
    lines = [
        paint(f"{note.title}{pin}", "bold"),
        paint(f"#{note.id} | updated {note.updated_at} | {pluralize(note.word_count, 'word')}", "gray"),
    ]
    if note.tags:
        lines.append("Tags: " + " ".join("#" + t for t in note.tags))
    lines.append("")
    lines.append(note.body or "(empty)")
    if backlinks:
        lines.append("")
        lines.append(paint("Linked from: ", "bold") + ", ".join(n.title for n in backlinks))
    return "\n".join(lines)


# ============================================================================
# 7. EXPENSE REPOSITORY
# ============================================================================

class ExpenseRepo:
    """Spending log with monthly budgets, summaries and simple analytics."""

    PAYMENT_METHODS = ("card", "cash", "transfer", "other")

    def __init__(self, db: Database, settings: SettingsRepo) -> None:
        self.db = db
        self.settings = settings

    @property
    def symbol(self) -> str:
        return self.settings.get("currency", "$") or "$"

    def money(self, cents: int) -> str:
        return format_money(cents, self.symbol)

    # -- CRUD ---------------------------------------------------------------
    def add(self, amount: Any, category: str = "other", description: str = "",
            date: Optional[Any] = None, method: str = "card") -> Expense:
        cents = parse_money(amount)
        if cents <= 0:
            raise ValidationError("Expense amount must be greater than zero.")
        category = require_text(category, "Category", 40).lower()
        if method not in self.PAYMENT_METHODS:
            raise ValidationError(f"Unknown payment method {method!r}. Use: {', '.join(self.PAYMENT_METHODS)}")
        if date is None:
            day = today()
        elif isinstance(date, dt.date):
            day = date
        else:
            day = parse_date(str(date))
        new_id = self.db.insert(
            "INSERT INTO expenses(amount_cents, category, description, date, payment_method) VALUES (?, ?, ?, ?, ?)",
            (cents, category, description.strip(), day.strftime(DATE_FMT), method))
        return self.get(new_id)

    def get(self, expense_id: int) -> Expense:
        row = self.db.query_one("SELECT * FROM expenses WHERE id = ?", (int(expense_id),))
        if row is None:
            raise NotFoundError(f"Expense #{expense_id} not found.")
        return Expense.from_row(row)

    def update(self, expense_id: int, **fields: Any) -> Expense:
        current = self.get(expense_id)
        sets: List[str] = []
        params: List[Any] = []
        if "amount" in fields:
            cents = parse_money(fields["amount"])
            if cents <= 0:
                raise ValidationError("Expense amount must be greater than zero.")
            sets.append("amount_cents = ?")
            params.append(cents)
        if "category" in fields:
            sets.append("category = ?")
            params.append(require_text(fields["category"], "Category", 40).lower())
        if "description" in fields:
            sets.append("description = ?")
            params.append(str(fields["description"]).strip())
        if "date" in fields:
            sets.append("date = ?")
            params.append(parse_date(str(fields["date"])).strftime(DATE_FMT))
        if "method" in fields:
            if fields["method"] not in self.PAYMENT_METHODS:
                raise ValidationError(f"Unknown payment method {fields['method']!r}.")
            sets.append("payment_method = ?")
            params.append(fields["method"])
        if sets:
            self.db.execute(f"UPDATE expenses SET {', '.join(sets)} WHERE id = ?", params + [current.id])
        return self.get(current.id)

    def delete(self, expense_id: int) -> None:
        expense = self.get(expense_id)
        self.db.execute("DELETE FROM expenses WHERE id = ?", (expense.id,))

    def list(self, start: Optional[dt.date] = None, end: Optional[dt.date] = None,
             category: Optional[str] = None, text: Optional[str] = None,
             limit: Optional[int] = None) -> List[Expense]:
        clauses: List[str] = []
        params: List[Any] = []
        if start:
            clauses.append("date >= ?")
            params.append(start.strftime(DATE_FMT))
        if end:
            clauses.append("date <= ?")
            params.append(end.strftime(DATE_FMT))
        if category:
            clauses.append("category = ?")
            params.append(category.lower())
        if text:
            clauses.append("description LIKE ?")
            params.append(f"%{text}%")
        sql = "SELECT * FROM expenses"
        if clauses:
            sql += " WHERE " + " AND ".join(clauses)
        sql += " ORDER BY date DESC, id DESC"
        if limit:
            sql += f" LIMIT {int(limit)}"
        return [Expense.from_row(r) for r in self.db.query(sql, params)]

    # -- aggregates ---------------------------------------------------------
    def total(self, start: Optional[dt.date] = None, end: Optional[dt.date] = None,
              category: Optional[str] = None) -> int:
        return sum(e.amount_cents for e in self.list(start, end, category))

    def by_category(self, start: Optional[dt.date] = None,
                    end: Optional[dt.date] = None) -> List[Tuple[str, int]]:
        totals: Dict[str, int] = collections.defaultdict(int)
        for expense in self.list(start, end):
            totals[expense.category] += expense.amount_cents
        return sorted(totals.items(), key=lambda pair: (-pair[1], pair[0]))

    def by_month(self, months: int = 6) -> List[Tuple[str, int]]:
        """Totals for the last *months* months, oldest first (zero filled)."""
        first = add_months(dt.date(today().year, today().month, 1), -(months - 1))
        totals: Dict[str, int] = {}
        cursor = first
        for _ in range(months):
            totals[cursor.strftime("%Y-%m")] = 0
            cursor = add_months(cursor, 1)
        for expense in self.list(start=first):
            key = expense.date[:7]
            if key in totals:
                totals[key] += expense.amount_cents
        return list(totals.items())

    def by_weekday(self, start: Optional[dt.date] = None, end: Optional[dt.date] = None) -> List[Tuple[str, int]]:
        totals = [0] * 7
        for expense in self.list(start, end):
            totals[expense.day.weekday()] += expense.amount_cents
        return [(WEEKDAYS[i][:3].title(), totals[i]) for i in range(7)]

    def daily_totals(self, start: dt.date, end: dt.date) -> List[Tuple[dt.date, int]]:
        sums: Dict[dt.date, int] = {d: 0 for d in date_range(start, end)}
        for expense in self.list(start, end):
            sums[expense.day] += expense.amount_cents
        return sorted(sums.items())

    def top_expenses(self, start: Optional[dt.date] = None, end: Optional[dt.date] = None,
                     count: int = 5) -> List[Expense]:
        return sorted(self.list(start, end), key=lambda e: -e.amount_cents)[:count]

    def categories(self) -> List[str]:
        used = [r["category"] for r in self.db.query("SELECT DISTINCT category FROM expenses ORDER BY category")]
        return sorted(set(used) | set(DEFAULT_CATEGORIES))

    # -- budgets ------------------------------------------------------------
    def set_budget(self, category: str, amount: Any) -> Budget:
        category = require_text(category, "Category", 40).lower()
        cents = parse_money(amount)
        if cents <= 0:
            raise ValidationError("Budget must be greater than zero.")
        self.db.execute(
            "INSERT INTO budgets(category, monthly_cents) VALUES (?, ?) "
            "ON CONFLICT(category) DO UPDATE SET monthly_cents = excluded.monthly_cents", (category, cents))
        return Budget(category, cents)

    def remove_budget(self, category: str) -> bool:
        return self.db.execute("DELETE FROM budgets WHERE category = ?", (category.lower(),)).rowcount > 0

    def budgets(self) -> List[Budget]:
        return [Budget(r["category"], r["monthly_cents"])
                for r in self.db.query("SELECT * FROM budgets ORDER BY category")]

    def budget_status(self, year: Optional[int] = None, month: Optional[int] = None) -> List[Dict[str, Any]]:
        year = year or today().year
        month = month or today().month
        start, end = month_bounds(year, month)
        spent = dict(self.by_category(start, end))
        report = []
        for budget in self.budgets():
            used = spent.get(budget.category, 0)
            report.append({
                "category": budget.category,
                "budget": budget.monthly_cents,
                "spent": used,
                "remaining": budget.monthly_cents - used,
                "fraction": used / budget.monthly_cents if budget.monthly_cents else 0.0,
            })
        return sorted(report, key=lambda item: -item["fraction"])

    # -- analytics ------------------------------------------------------------
    def month_forecast(self) -> Dict[str, Any]:
        """Project this month's total from the average spend so far."""
        day = today()
        start, end = month_bounds(day.year, day.month)
        spent = self.total(start, day)
        elapsed = (day - start).days + 1
        days_in_month = (end - start).days + 1
        projected = int(round(spent / elapsed * days_in_month))
        return {"spent": spent, "elapsed_days": elapsed, "days_in_month": days_in_month,
                "daily_average": spent / elapsed, "projected": projected}

    def anomalies(self, threshold: float = 2.0, min_samples: int = 5) -> List[Expense]:
        """Expenses far above the typical amount for their category (z-score)."""
        grouped: Dict[str, List[Expense]] = collections.defaultdict(list)
        for expense in self.list():
            grouped[expense.category].append(expense)
        flagged: List[Expense] = []
        for items in grouped.values():
            if len(items) < min_samples:
                continue
            amounts = [e.amount_cents for e in items]
            mean = statistics.mean(amounts)
            spread = statistics.pstdev(amounts)
            if spread == 0:
                continue
            flagged.extend(e for e in items if (e.amount_cents - mean) / spread >= threshold)
        return sorted(flagged, key=lambda e: -e.amount_cents)

    def merchants(self, count: int = 5) -> List[Tuple[str, int, int]]:
        """Most frequent descriptions: (description, times, total_cents)."""
        tally: Dict[str, List[int]] = collections.defaultdict(list)
        for expense in self.list():
            key = expense.description.strip().lower()
            if key:
                tally[key].append(expense.amount_cents)
        ranked = sorted(tally.items(), key=lambda kv: (-len(kv[1]), -sum(kv[1]), kv[0]))
        return [(name, len(values), sum(values)) for name, values in ranked[:count]]

    def import_csv(self, text: str) -> int:
        """Import rows with columns date,amount,category,description[,method]."""
        reader = csv.DictReader(io.StringIO(text))
        required = {"date", "amount"}
        if not reader.fieldnames or not required <= {f.strip().lower() for f in reader.fieldnames}:
            raise ValidationError("CSV needs at least 'date' and 'amount' columns.")
        imported = 0
        with self.db.transaction():
            for raw in reader:
                row = {(k or "").strip().lower(): (v or "").strip() for k, v in raw.items()}
                self.add(row["amount"], row.get("category") or "other", row.get("description", ""),
                         row["date"], row.get("method") or "card")
                imported += 1
        return imported


def render_expenses(repo: ExpenseRepo, expenses: Sequence[Expense], title: Optional[str] = None) -> str:
    rows = [[e.id, e.date, e.category, truncate(e.description, 30), e.payment_method, repo.money(e.amount_cents)]
            for e in expenses]
    return render_table(["ID", "Date", "Category", "Description", "Method", "Amount"], rows,
                        aligns=["right", "left", "left", "left", "left", "right"],
                        title=title, empty="No expenses found.")


# ============================================================================
# 8. HABIT REPOSITORY
# ============================================================================

class HabitRepo:
    """Habits with daily, weekday or weekly targets, streaks and heatmaps."""

    def __init__(self, db: Database) -> None:
        self.db = db

    # -- CRUD ---------------------------------------------------------------
    def add(self, name: str, description: str = "", frequency: str = "daily", target: int = 1) -> Habit:
        name = require_text(name, "Habit name", 60)
        if frequency not in HABIT_FREQUENCIES:
            raise ValidationError(f"Frequency must be one of: {', '.join(HABIT_FREQUENCIES)}")
        if int(target) < 1:
            raise ValidationError("Target must be at least 1.")
        if self.db.query_one("SELECT 1 FROM habits WHERE name = ?", (name,)):
            raise ValidationError(f"Habit {name!r} already exists.")
        new_id = self.db.insert(
            "INSERT INTO habits(name, description, frequency, target, created_at) VALUES (?, ?, ?, ?, ?)",
            (name, description.strip(), frequency, int(target), now_str()))
        return self.get(new_id)

    def get(self, ident: Any) -> Habit:
        if isinstance(ident, int) or (isinstance(ident, str) and ident.isdigit()):
            row = self.db.query_one("SELECT * FROM habits WHERE id = ?", (int(ident),))
        else:
            row = self.db.query_one("SELECT * FROM habits WHERE name = ?", (str(ident).strip(),))
        if row is None:
            raise NotFoundError(f"Habit {ident!r} not found.")
        return Habit.from_row(row)

    def list(self, include_archived: bool = False) -> List[Habit]:
        sql = "SELECT * FROM habits"
        if not include_archived:
            sql += " WHERE archived = 0"
        return [Habit.from_row(r) for r in self.db.query(sql + " ORDER BY name")]

    def archive(self, ident: Any, archived: bool = True) -> Habit:
        habit = self.get(ident)
        self.db.execute("UPDATE habits SET archived = ? WHERE id = ?", (int(archived), habit.id))
        return self.get(habit.id)

    def delete(self, ident: Any) -> None:
        habit = self.get(ident)
        self.db.execute("DELETE FROM habits WHERE id = ?", (habit.id,))

    # -- logging ------------------------------------------------------------
    def log(self, ident: Any, day: Optional[Any] = None, count: int = 1) -> int:
        """Record *count* completions on a day; returns the new total for that day."""
        habit = self.get(ident)
        if count < 1:
            raise ValidationError("Count must be at least 1.")
        target_day = self._coerce_day(day)
        if target_day > today():
            raise ValidationError("Cannot log a habit in the future.")
        self.db.execute(
            "INSERT INTO habit_logs(habit_id, date, count) VALUES (?, ?, ?) "
            "ON CONFLICT(habit_id, date) DO UPDATE SET count = count + excluded.count",
            (habit.id, target_day.strftime(DATE_FMT), count))
        return self.count_on(habit, target_day)

    def unlog(self, ident: Any, day: Optional[Any] = None) -> bool:
        habit = self.get(ident)
        target_day = self._coerce_day(day)
        cursor = self.db.execute("DELETE FROM habit_logs WHERE habit_id = ? AND date = ?",
                                 (habit.id, target_day.strftime(DATE_FMT)))
        return cursor.rowcount > 0

    @staticmethod
    def _coerce_day(day: Optional[Any]) -> dt.date:
        if day is None:
            return today()
        if isinstance(day, dt.date):
            return day
        return parse_date(str(day))

    def count_on(self, habit: Habit, day: dt.date) -> int:
        return int(self.db.scalar(
            "SELECT count FROM habit_logs WHERE habit_id = ? AND date = ?",
            (habit.id, day.strftime(DATE_FMT)), default=0))

    def counts(self, habit: Habit) -> Dict[dt.date, int]:
        rows = self.db.query("SELECT date, count FROM habit_logs WHERE habit_id = ?", (habit.id,))
        return {dt.datetime.strptime(r["date"], DATE_FMT).date(): r["count"] for r in rows}

    # -- evaluation ---------------------------------------------------------
    def _periods(self, habit: Habit, counts: Dict[dt.date, int]) -> List[Tuple[dt.date, bool]]:
        """Chronological (period start, achieved?) pairs up to and including today."""
        start = min([habit.created_day] + list(counts))
        end = today()
        periods: List[Tuple[dt.date, bool]] = []
        if habit.frequency == "weekly":
            cursor = start_of_week(start)
            while cursor <= end:
                total = sum(counts.get(cursor + dt.timedelta(days=d), 0) for d in range(7))
                periods.append((cursor, total >= habit.target))
                cursor += dt.timedelta(days=7)
        else:
            for day in date_range(start, end):
                if habit.frequency == "weekdays" and day.weekday() >= 5:
                    continue
                periods.append((day, counts.get(day, 0) >= habit.target))
        return periods

    def streaks(self, ident: Any) -> Tuple[int, int]:
        """Return (current streak, longest streak) measured in periods."""
        habit = self.get(ident) if not isinstance(ident, Habit) else ident
        periods = self._periods(habit, self.counts(habit))
        if periods and not periods[-1][1]:
            current_start = start_of_week(today()) if habit.frequency == "weekly" else today()
            if periods[-1][0] == current_start:
                periods = periods[:-1]  # the current period is still in progress
        current = 0
        for _, achieved in reversed(periods):
            if not achieved:
                break
            current += 1
        longest = run = 0
        for _, achieved in periods:
            run = run + 1 if achieved else 0
            longest = max(longest, run)
        return current, longest

    def completion_rate(self, ident: Any, days: int = 30) -> float:
        habit = self.get(ident) if not isinstance(ident, Habit) else ident
        cutoff = today() - dt.timedelta(days=days - 1)
        if habit.frequency == "weekly":
            cutoff = start_of_week(cutoff)
        periods = [p for p in self._periods(habit, self.counts(habit)) if p[0] >= cutoff]
        if not periods:
            return 0.0
        return sum(1 for _, achieved in periods if achieved) / len(periods)

    def is_complete(self, habit: Habit, day: Optional[dt.date] = None) -> bool:
        day = day or today()
        if habit.frequency == "weekly":
            monday = start_of_week(day)
            counts = self.counts(habit)
            return sum(counts.get(monday + dt.timedelta(days=d), 0) for d in range(7)) >= habit.target
        return self.count_on(habit, day) >= habit.target

    def is_due(self, habit: Habit, day: Optional[dt.date] = None) -> bool:
        day = day or today()
        if habit.frequency == "weekdays":
            return day.weekday() < 5
        return True

    def today_status(self) -> List[Dict[str, Any]]:
        status = []
        for habit in self.list():
            if not self.is_due(habit):
                continue
            current, longest = self.streaks(habit)
            status.append({
                "habit": habit,
                "count": self.count_on(habit, today()),
                "done": self.is_complete(habit),
                "streak": current,
                "best": longest,
            })
        return status

    def week_matrix(self, ident: Any, weeks: int = 1) -> List[bool]:
        """Completion flags for each of the last 7*weeks days (oldest first)."""
        habit = self.get(ident) if not isinstance(ident, Habit) else ident
        counts = self.counts(habit)
        start = today() - dt.timedelta(days=7 * weeks - 1)
        return [counts.get(day, 0) >= habit.target for day in date_range(start, today())]

    def heatmap(self, ident: Any, weeks: int = 12) -> str:
        """GitHub style grid: rows are weekdays, columns are weeks."""
        habit = self.get(ident) if not isinstance(ident, Habit) else ident
        counts = self.counts(habit)
        first_monday = start_of_week(today()) - dt.timedelta(weeks=weeks - 1)
        lines = []
        for weekday in range(7):
            cells = []
            for week in range(weeks):
                day = first_monday + dt.timedelta(weeks=week, days=weekday)
                if day > today():
                    cells.append(" ")
                elif counts.get(day, 0) >= habit.target:
                    cells.append(paint("█", "green"))
                elif counts.get(day, 0) > 0:
                    cells.append(paint("▒", "yellow"))
                else:
                    cells.append(paint("·", "gray"))
            lines.append(f"{WEEKDAYS[weekday][:3].title()} " + " ".join(cells))
        return "\n".join(lines)

    def weekly_report(self) -> List[Dict[str, Any]]:
        report = []
        for habit in self.list():
            flags = self.week_matrix(habit)
            report.append({"habit": habit, "flags": flags, "done_days": sum(flags)})
        return report


def render_habit_status(rows: Sequence[Dict[str, Any]]) -> str:
    table = []
    for item in rows:
        habit: Habit = item["habit"]
        mark = paint("done", "green") if item["done"] else paint("pending", "yellow")
        progress = f"{item['count']}/{habit.target}"
        table.append([habit.name, habit.frequency, progress, mark, f"{item['streak']} (best {item['best']})"])
    return render_table(["Habit", "Frequency", "Today", "State", "Streak"], table,
                        aligns=["left", "left", "right", "left", "left"],
                        empty="No habits due today.")


# ============================================================================
# 9. TIME TRACKING AND POMODORO
# ============================================================================

class TimeRepo:
    """Start/stop timers attached to tasks, plus manual entries and totals."""

    def __init__(self, db: Database, tasks: TaskRepo) -> None:
        self.db = db
        self.tasks = tasks

    def get(self, entry_id: int) -> TimeEntry:
        row = self.db.query_one("SELECT * FROM time_entries WHERE id = ?", (int(entry_id),))
        if row is None:
            raise NotFoundError(f"Time entry #{entry_id} not found.")
        return TimeEntry.from_row(row)

    def active(self) -> Optional[TimeEntry]:
        row = self.db.query_one("SELECT * FROM time_entries WHERE ended_at IS NULL ORDER BY id DESC LIMIT 1")
        return TimeEntry.from_row(row) if row else None

    def start(self, task_id: Optional[int] = None, note: str = "") -> TimeEntry:
        if self.active() is not None:
            raise ValidationError("A timer is already running. Stop it first.")
        if task_id is not None:
            self.tasks.get(task_id)
        new_id = self.db.insert(
            "INSERT INTO time_entries(task_id, started_at, note) VALUES (?, ?, ?)",
            (task_id, now_str(), note.strip()))
        return self.get(new_id)

    def stop(self) -> TimeEntry:
        entry = self.active()
        if entry is None:
            raise ValidationError("No timer is running.")
        self.db.execute("UPDATE time_entries SET ended_at = ? WHERE id = ?", (now_str(), entry.id))
        return self.get(entry.id)

    def switch(self, task_id: Optional[int] = None, note: str = "") -> TimeEntry:
        """Stop the running timer (if any) and immediately start another."""
        with self.db.transaction():
            if self.active() is not None:
                self.stop()
            return self.start(task_id, note)

    def add_manual(self, minutes: int, task_id: Optional[int] = None, note: str = "",
                   day: Optional[Any] = None) -> TimeEntry:
        if minutes <= 0:
            raise ValidationError("Minutes must be positive.")
        if task_id is not None:
            self.tasks.get(task_id)
        target = HabitRepo._coerce_day(day)
        started = dt.datetime.combine(target, dt.time(9, 0))
        ended = started + dt.timedelta(minutes=minutes)
        new_id = self.db.insert(
            "INSERT INTO time_entries(task_id, started_at, ended_at, note) VALUES (?, ?, ?, ?)",
            (task_id, started.strftime(DATETIME_FMT), ended.strftime(DATETIME_FMT), note.strip()))
        return self.get(new_id)

    def delete(self, entry_id: int) -> None:
        entry = self.get(entry_id)
        self.db.execute("DELETE FROM time_entries WHERE id = ?", (entry.id,))

    def list(self, start: Optional[dt.date] = None, end: Optional[dt.date] = None,
             task_id: Optional[int] = None) -> List[TimeEntry]:
        clauses: List[str] = []
        params: List[Any] = []
        if start:
            clauses.append("substr(started_at, 1, 10) >= ?")
            params.append(start.strftime(DATE_FMT))
        if end:
            clauses.append("substr(started_at, 1, 10) <= ?")
            params.append(end.strftime(DATE_FMT))
        if task_id is not None:
            clauses.append("task_id = ?")
            params.append(task_id)
        sql = "SELECT * FROM time_entries"
        if clauses:
            sql += " WHERE " + " AND ".join(clauses)
        sql += " ORDER BY started_at DESC, id DESC"
        return [TimeEntry.from_row(r) for r in self.db.query(sql, params)]

    # -- aggregates ---------------------------------------------------------
    def total_seconds(self, start: Optional[dt.date] = None, end: Optional[dt.date] = None) -> int:
        return sum(e.seconds for e in self.list(start, end))

    def by_task(self, start: Optional[dt.date] = None, end: Optional[dt.date] = None) -> List[Tuple[str, int]]:
        totals: Dict[str, int] = collections.defaultdict(int)
        for entry in self.list(start, end):
            if entry.task_id is None:
                label = "(no task)"
            else:
                try:
                    label = f"#{entry.task_id} {self.tasks.get(entry.task_id).title}"
                except NotFoundError:
                    label = f"#{entry.task_id} (deleted)"
            totals[label] += entry.seconds
        return sorted(totals.items(), key=lambda kv: (-kv[1], kv[0]))

    def by_project(self, start: Optional[dt.date] = None, end: Optional[dt.date] = None) -> List[Tuple[str, int]]:
        totals: Dict[str, int] = collections.defaultdict(int)
        for entry in self.list(start, end):
            label = "(no project)"
            if entry.task_id is not None:
                try:
                    label = self.tasks.get(entry.task_id).project_name or label
                except NotFoundError:
                    pass
            totals[label] += entry.seconds
        return sorted(totals.items(), key=lambda kv: (-kv[1], kv[0]))

    def by_day(self, start: dt.date, end: dt.date) -> List[Tuple[dt.date, int]]:
        sums: Dict[dt.date, int] = {d: 0 for d in date_range(start, end)}
        for entry in self.list(start, end):
            day = parse_datetime(entry.started_at).date()
            if day in sums:
                sums[day] += entry.seconds
        return sorted(sums.items())


class PomodoroTimer:
    """A blocking pomodoro loop: work sessions separated by short breaks."""

    def __init__(self, timers: TimeRepo, settings: SettingsRepo,
                 sleep: Callable[[float], None] = time.sleep,
                 out: Callable[[str], None] = print) -> None:
        self.timers = timers
        self.settings = settings
        self.sleep = sleep
        self.out = out

    def _countdown(self, label: str, minutes: int) -> None:
        total = minutes * 60
        step = 60 if total >= 60 else total
        elapsed = 0
        while elapsed < total:
            chunk = min(step, total - elapsed)
            self.sleep(chunk)
            elapsed += chunk
            remaining = total - elapsed
            self.out(f"  {label}: {progress_bar(elapsed / total, 20)} ({human_duration(remaining)} left)")

    def run(self, task_id: Optional[int] = None, cycles: int = 1,
            work_minutes: Optional[int] = None, break_minutes: Optional[int] = None) -> List[TimeEntry]:
        work = work_minutes or self.settings.get_int("pomodoro_minutes", 25)
        rest = break_minutes if break_minutes is not None else self.settings.get_int("break_minutes", 5)
        if work <= 0 or cycles <= 0:
            raise ValidationError("Work minutes and cycles must be positive.")
        entries: List[TimeEntry] = []
        for cycle in range(1, cycles + 1):
            self.out(paint(f"Pomodoro {cycle}/{cycles}: focus for {work} minutes", "bold"))
            self.timers.start(task_id, f"pomodoro {cycle}/{cycles}")
            try:
                self._countdown("focus", work)
            finally:
                entries.append(self.timers.stop())
            if cycle < cycles and rest > 0:
                self.out(f"Break time: {rest} minutes")
                self._countdown("break", rest)
        self.out(paint("Pomodoro session complete.", "green"))
        return entries


def render_time_entries(entries: Sequence[TimeEntry], tasks: TaskRepo) -> str:
    rows = []
    for entry in entries:
        title = ""
        if entry.task_id is not None:
            try:
                title = tasks.get(entry.task_id).title
            except NotFoundError:
                title = "(deleted)"
        state = paint("running", "green") if entry.running else human_duration(entry.seconds)
        rows.append([entry.id, entry.started_at, title, truncate(entry.note, 24), state])
    return render_table(["ID", "Started", "Task", "Note", "Duration"], rows,
                        aligns=["right", "left", "left", "left", "right"], empty="No time entries.")


# ============================================================================
# 10. REPORTS AND DASHBOARDS
# ============================================================================

class App:
    """Container that wires every repository to a single database."""

    def __init__(self, path: str = ":memory:") -> None:
        self.db = Database(path)
        self.settings = SettingsRepo(self.db)
        self.projects = ProjectRepo(self.db)
        self.tasks = TaskRepo(self.db, self.projects)
        self.notes = NoteRepo(self.db)
        self.expenses = ExpenseRepo(self.db, self.settings)
        self.habits = HabitRepo(self.db)
        self.timers = TimeRepo(self.db, self.tasks)

    def close(self) -> None:
        self.db.close()


def productivity_score(app: App) -> int:
    """
    A rough 0-100 score for the last 7 days.

    40 points for finishing tasks (capped at 10), 30 points for habit
    completion, 20 points for tracked time (capped at 20 hours) and a penalty
    of 3 points for each overdue task (max 30).
    """
    week_start = today() - dt.timedelta(days=6)
    finished = len(app.tasks.completed_between(week_start, today()))
    task_points = min(finished, 10) / 10 * 40
    habits = app.habits.list()
    if habits:
        rates = [app.habits.completion_rate(h, 7) for h in habits]
        habit_points = statistics.mean(rates) * 30
    else:
        habit_points = 15.0
    hours = app.timers.total_seconds(week_start, today()) / 3600
    time_points = min(hours, 20) / 20 * 20
    penalty = min(len(app.tasks.list(overdue=True)) * 3, 30)
    base = task_points + habit_points + time_points + 10  # 10 points for showing up
    return int(clamp(round(base - penalty), 0, 100))


def render_dashboard(app: App) -> str:
    day = today()
    sections: List[str] = []
    sections.append(paint(f"{APP_NAME} dashboard - {day.strftime('%A, %d %B %Y')}", "bold", "cyan"))
    sections.append("")

    counts = app.tasks.counts_by_status()
    overdue = app.tasks.list(overdue=True)
    sections.append(paint("Tasks", "bold"))
    sections.append(
        f"  open: {counts['todo'] + counts['doing']}   in progress: {counts['doing']}   "
        f"done: {counts['done']}   overdue: " + paint(str(len(overdue)), "red" if overdue else "green"))
    due_today = app.tasks.due_today()
    if due_today:
        sections.append(render_tasks(due_today, title="  Due today"))
    elif overdue:
        sections.append(render_tasks(overdue[:5], title="  Overdue"))
    sections.append("")

    status = app.habits.today_status()
    sections.append(paint("Habits", "bold"))
    if status:
        finished = sum(1 for item in status if item["done"])
        sections.append(f"  {finished}/{len(status)} done today  {progress_bar(finished / len(status), 16)}")
        for item in status:
            mark = paint("[x]", "green") if item["done"] else paint("[ ]", "yellow")
            sections.append(f"  {mark} {item['habit'].name} (streak {item['streak']})")
    else:
        sections.append("  No habits due today.")
    sections.append("")

    start, end = month_bounds(day.year, day.month)
    spent = app.expenses.total(start, end)
    sections.append(paint("Money", "bold"))
    sections.append(f"  spent this month: {app.expenses.money(spent)}")
    if spent:
        forecast = app.expenses.month_forecast()
        sections.append(f"  projected month total: {app.expenses.money(forecast['projected'])}")
    for item in app.expenses.budget_status()[:3]:
        flag = paint("OVER", "red") if item["remaining"] < 0 else "ok"
        sections.append(f"  {item['category']:<14} {progress_bar(item['fraction'], 14)} {flag}")
    sections.append("")

    seconds = app.timers.total_seconds(day, day)
    active = app.timers.active()
    sections.append(paint("Time", "bold"))
    sections.append(f"  tracked today: {human_duration(seconds)}" + ("   (timer running)" if active else ""))
    sections.append("")

    notes = app.notes.list(pinned_only=True, limit=3)
    if notes:
        sections.append(paint("Pinned notes", "bold"))
        for note in notes:
            sections.append(f"  * {note.title}")
        sections.append("")

    score = productivity_score(app)
    sections.append(f"Productivity score (7 days): {paint(str(score), 'bold')}/100  {progress_bar(score / 100, 20)}")
    return "\n".join(sections)


def render_weekly_review(app: App) -> str:
    end = today()
    start = end - dt.timedelta(days=6)
    lines = [paint(f"Weekly review: {start} to {end}", "bold", "cyan"), ""]

    done = app.tasks.completed_between(start, end)
    lines.append(paint(f"Completed tasks ({len(done)})", "bold"))
    for task in done[:15]:
        lines.append(f"  [x] {task.title}")
    if not done:
        lines.append("  (none)")
    series = [count for _, count in app.tasks.completion_by_day(7)]
    lines.append("  trend: " + sparkline(series) + "  " + " ".join(str(c) for c in series))
    lines.append("")

    upcoming = app.tasks.due_soon(7)
    lines.append(paint(f"Coming up ({len(upcoming)})", "bold"))
    for task in upcoming[:10]:
        lines.append(f"  {task.due_date}  {task.title}")
    if not upcoming:
        lines.append("  (nothing due in the next week)")
    lines.append("")

    lines.append(paint("Habits", "bold"))
    report = app.habits.weekly_report()
    if report:
        for item in report:
            strip = "".join("#" if flag else "." for flag in item["flags"])
            lines.append(f"  {item['habit'].name:<18} {strip}  {item['done_days']}/7")
    else:
        lines.append("  (no habits yet)")
    lines.append("")

    spent = app.expenses.total(start, end)
    lines.append(paint("Spending", "bold") + f"  {app.expenses.money(spent)}")
    categories = app.expenses.by_category(start, end)
    if categories:
        lines.append(bar_chart([(c, v / 100) for c, v in categories[:5]], width=24,
                               formatter=lambda v: app.expenses.symbol + f"{v:,.2f}"))
    lines.append("")

    seconds = app.timers.total_seconds(start, end)
    lines.append(paint("Time tracked", "bold") + f"  {human_duration(seconds)}")
    by_day = app.timers.by_day(start, end)
    lines.append("  " + sparkline([s for _, s in by_day]))
    lines.append("")
    lines.append(f"Productivity score: {productivity_score(app)}/100")
    return "\n".join(lines)


def render_month_calendar(app: App, year: Optional[int] = None, month: Optional[int] = None) -> str:
    """Month grid; days with tasks due are marked with '*', today with brackets."""
    year = year or today().year
    month = month or today().month
    start, end = month_bounds(year, month)
    due_days = {t.due_date for t in app.tasks.list(due_before=end) if t.due_date and t.due_date >= start.strftime(DATE_FMT)}
    lines = [paint(f"{calendar.month_name[month]} {year}".center(28), "bold"), "Mo   Tu   We   Th   Fr   Sa   Su"]
    for week in calendar.Calendar(firstweekday=0).monthdatescalendar(year, month):
        cells = []
        for day in week:
            if day.month != month:
                cells.append("    ")
                continue
            mark = "*" if day.strftime(DATE_FMT) in due_days else " "
            text = f"{day.day:2d}{mark}"
            cells.append(f"[{text[:-1]}]" if day == today() else f" {text}")
        lines.append(" ".join(cells))
    lines.append("")
    lines.append("* = task due, [ ] = today")
    return "\n".join(lines)


def global_search(app: App, query: str) -> str:
    """Search tasks, notes, expenses and habits at once."""
    query = require_text(query, "Search query", 100)
    out: List[str] = []
    tasks = app.tasks.search(query)
    if tasks:
        out.append(render_tasks(tasks[:10], title=f"Tasks ({len(tasks)})"))
    results = app.notes.search(query, limit=5)
    if results:
        rows = [[note.id, note.title, truncate(app.notes.snippet(note, query), 50), f"{score:.1f}"]
                for note, score in results]
        out.append(render_table(["ID", "Title", "Snippet", "Score"], rows, aligns=["right", "left", "left", "right"],
                                title=f"Notes ({len(results)})"))
    expenses = app.expenses.list(text=query, limit=10)
    if expenses:
        out.append(render_expenses(app.expenses, expenses, title=f"Expenses ({len(expenses)})"))
    habits = [h for h in app.habits.list() if query.lower() in (h.name + " " + h.description).lower()]
    if habits:
        out.append(render_table(["ID", "Habit", "Frequency"], [[h.id, h.name, h.frequency] for h in habits],
                                title=f"Habits ({len(habits)})"))
    return "\n\n".join(out) if out else f"Nothing found for {query!r}."


def render_expense_report(app: App, year: Optional[int] = None, month: Optional[int] = None) -> str:
    year = year or today().year
    month = month or today().month
    start, end = month_bounds(year, month)
    exp = app.expenses
    lines = [paint(f"Expense report - {calendar.month_name[month]} {year}", "bold", "cyan")]
    total = exp.total(start, end)
    lines.append(f"Total: {exp.money(total)}")
    categories = exp.by_category(start, end)
    if categories:
        lines.append("")
        lines.append("By category:")
        lines.append(bar_chart([(c, v / 100) for c, v in categories], width=28,
                               formatter=lambda v: exp.symbol + f"{v:,.2f}"))
        lines.append("")
        lines.append("By weekday:")
        lines.append(bar_chart([(d, v / 100) for d, v in exp.by_weekday(start, end)], width=28,
                               formatter=lambda v: exp.symbol + f"{v:,.2f}", color="magenta"))
        biggest = exp.top_expenses(start, end, 3)
        lines.append("")
        lines.append(render_expenses(exp, biggest, title="Largest expenses"))
    status = exp.budget_status(year, month)
    if status:
        rows = []
        for item in status:
            left = exp.money(item["remaining"])
            rows.append([item["category"], exp.money(item["budget"]), exp.money(item["spent"]),
                         paint(left, "red") if item["remaining"] < 0 else left,
                         progress_bar(item["fraction"], 14)])
        lines.append("")
        lines.append(render_table(["Category", "Budget", "Spent", "Left", "Used"], rows,
                                  aligns=["left", "right", "right", "right", "left"], title="Budgets"))
    trend = exp.by_month(6)
    lines.append("")
    lines.append("Last 6 months: " + sparkline([v for _, v in trend]) + "  " +
                 "  ".join(f"{m[5:]}:{exp.money(v)}" for m, v in trend))
    flagged = exp.anomalies()
    if flagged:
        lines.append("")
        lines.append(render_expenses(exp, flagged[:3], title="Unusually large for their category"))
    return "\n".join(lines)


def render_time_report(app: App, days: int = 7) -> str:
    end = today()
    start = end - dt.timedelta(days=days - 1)
    timers = app.timers
    lines = [paint(f"Time report: {start} to {end}", "bold", "cyan"),
             f"Total tracked: {human_duration(timers.total_seconds(start, end))}", ""]
    by_task = timers.by_task(start, end)
    if by_task:
        lines.append("By task:")
        lines.append(bar_chart([(label, secs / 3600) for label, secs in by_task[:8]], width=24,
                               formatter=lambda h: f"{h:.1f}h"))
        lines.append("")
        lines.append("By project:")
        lines.append(bar_chart([(label, secs / 3600) for label, secs in timers.by_project(start, end)], width=24,
                               formatter=lambda h: f"{h:.1f}h", color="green"))
        lines.append("")
        lines.append("By day: " + sparkline([s for _, s in timers.by_day(start, end)]))
    else:
        lines.append("No time tracked in this period.")
    return "\n".join(lines)


# ============================================================================
# 11. IMPORT / EXPORT
# ============================================================================

EXPORT_VERSION = 1


def export_all(app: App) -> Dict[str, Any]:
    """Serialise the whole database into plain python data (JSON friendly)."""
    tasks = app.tasks.list(status=["*"], sort="id")
    habits = app.habits.list(include_archived=True)
    logs = []
    for habit in habits:
        for day, count in sorted(app.habits.counts(habit).items()):
            logs.append({"habit": habit.name, "date": day.strftime(DATE_FMT), "count": count})
    time_rows = []
    for entry in app.timers.list():
        title = None
        if entry.task_id is not None:
            with contextlib.suppress(NotFoundError):
                title = app.tasks.get(entry.task_id).title
        time_rows.append({"task": title, "started_at": entry.started_at,
                          "ended_at": entry.ended_at, "note": entry.note})
    return {
        "app": APP_NAME,
        "export_version": EXPORT_VERSION,
        "exported_at": now_str(),
        "settings": app.settings.all(),
        "projects": [asdict(p) for p in app.projects.list(include_archived=True)],
        "tasks": [asdict(t) for t in tasks],
        "notes": [asdict(n) for n in app.notes.list()],
        "expenses": [asdict(e) for e in app.expenses.list()],
        "budgets": [asdict(b) for b in app.expenses.budgets()],
        "habits": [asdict(h) for h in habits],
        "habit_logs": logs,
        "time_entries": time_rows,
    }


def export_json(app: App) -> str:
    return json.dumps(export_all(app), indent=2, sort_keys=True)


def import_json(app: App, payload: Any) -> Dict[str, int]:
    """
    Merge an export into the database. Existing items with the same name or
    title are left untouched; everything else is added. Returns counts.
    """
    data = json.loads(payload) if isinstance(payload, (str, bytes)) else payload
    if not isinstance(data, dict) or data.get("app") != APP_NAME:
        raise ValidationError("This does not look like a LifeDesk export.")
    added: Dict[str, int] = collections.defaultdict(int)
    with app.db.transaction():
        for key, value in data.get("settings", {}).items():
            app.settings.set(key, value)
        for item in data.get("projects", []):
            if not app.db.query_one("SELECT 1 FROM projects WHERE name = ?", (item["name"],)):
                project = app.projects.add(item["name"], item.get("color", "blue"))
                if item.get("archived"):
                    app.projects.archive(project.id)
                added["projects"] += 1
        existing_tasks = {(t.title, t.due_date) for t in app.tasks.list(status=["*"])}
        for item in data.get("tasks", []):
            if (item["title"], item.get("due_date")) in existing_tasks:
                continue
            task = app.tasks.add(item["title"], item.get("description", ""), item.get("priority", 2),
                                 item.get("due_date"), item.get("project_name"), item.get("tags", []),
                                 item.get("recurrence"))
            if item.get("status") in ("doing", "done", "cancelled"):
                app.tasks.update(task.id, status=item["status"])
            added["tasks"] += 1
        for item in data.get("notes", []):
            if not app.db.query_one("SELECT 1 FROM notes WHERE title = ?", (item["title"],)):
                app.notes.add(item["title"], item.get("body", ""), item.get("tags", []), item.get("pinned", False))
                added["notes"] += 1
        existing_expenses = {(e.date, e.amount_cents, e.category, e.description) for e in app.expenses.list()}
        for item in data.get("expenses", []):
            key = (item["date"], item["amount_cents"], item["category"], item.get("description", ""))
            if key in existing_expenses:
                continue
            app.expenses.add(item["amount_cents"] / 100, item["category"], item.get("description", ""),
                             item["date"], item.get("payment_method", "card"))
            added["expenses"] += 1
        for item in data.get("budgets", []):
            app.expenses.set_budget(item["category"], item["monthly_cents"] / 100)
            added["budgets"] += 1
        for item in data.get("habits", []):
            if not app.db.query_one("SELECT 1 FROM habits WHERE name = ?", (item["name"],)):
                habit = app.habits.add(item["name"], item.get("description", ""),
                                       item.get("frequency", "daily"), item.get("target", 1))
                if item.get("archived"):
                    app.habits.archive(habit.id)
                added["habits"] += 1
        for item in data.get("habit_logs", []):
            habit = app.habits.get(item["habit"])
            day = parse_date(item["date"])
            if app.habits.count_on(habit, day) == 0:
                app.habits.log(habit.id, day, item.get("count", 1))
                added["habit_logs"] += 1
    return dict(added)


def export_csv(app: App, table: str) -> str:
    """Export one table (tasks, notes, expenses, habits, time) as CSV text."""
    buffer = io.StringIO()
    writer = csv.writer(buffer, lineterminator="\n")
    if table == "tasks":
        writer.writerow(["id", "title", "status", "priority", "due_date", "project", "tags", "created_at", "completed_at"])
        for t in app.tasks.list(status=["*"], sort="id"):
            writer.writerow([t.id, t.title, t.status, t.priority_name, t.due_date or "",
                             t.project_name or "", ",".join(t.tags), t.created_at, t.completed_at or ""])
    elif table == "notes":
        writer.writerow(["id", "title", "tags", "pinned", "words", "updated_at"])
        for n in app.notes.list():
            writer.writerow([n.id, n.title, ",".join(n.tags), int(n.pinned), n.word_count, n.updated_at])
    elif table == "expenses":
        writer.writerow(["date", "amount", "category", "description", "method"])
        for e in reversed(app.expenses.list()):
            writer.writerow([e.date, f"{e.amount_cents / 100:.2f}", e.category, e.description, e.payment_method])
    elif table == "habits":
        writer.writerow(["habit", "date", "count"])
        for h in app.habits.list(include_archived=True):
            for day, count in sorted(app.habits.counts(h).items()):
                writer.writerow([h.name, day.strftime(DATE_FMT), count])
    elif table == "time":
        writer.writerow(["id", "task_id", "started_at", "ended_at", "seconds", "note"])
        for e in reversed(app.timers.list()):
            writer.writerow([e.id, e.task_id or "", e.started_at, e.ended_at or "", e.seconds, e.note])
    else:
        raise ValidationError(f"Unknown table {table!r}. Choose tasks, notes, expenses, habits or time.")
    return buffer.getvalue()


def export_notes_markdown(app: App, folder: str) -> List[str]:
    """Write every note to <folder>/<slug>.md with a small front matter block."""
    os.makedirs(folder, exist_ok=True)
    written: List[str] = []
    used: Dict[str, int] = collections.defaultdict(int)
    for note in app.notes.list():
        slug = slugify(note.title)
        used[slug] += 1
        name = slug if used[slug] == 1 else f"{slug}-{used[slug]}"
        path = os.path.join(folder, name + ".md")
        front = ["---", f"title: {note.title}", f"tags: [{', '.join(note.tags)}]",
                 f"updated: {note.updated_at}", "---", ""]
        with open(path, "w", encoding="utf-8") as handle:
            handle.write("\n".join(front) + note.body.rstrip() + "\n")
        written.append(path)
    return written


def backup_database(app: App, directory: Optional[str] = None) -> str:
    """Create a timestamped copy of the database file."""
    if app.db.path == ":memory:":
        raise ValidationError("An in-memory database cannot be backed up to a file.")
    directory = directory or os.path.join(os.path.dirname(os.path.abspath(app.db.path)), "backups")
    os.makedirs(directory, exist_ok=True)
    stamp = now().strftime("%Y%m%d-%H%M%S")
    return app.db.backup(os.path.join(directory, f"lifedesk-{stamp}.db"))


# ============================================================================
# 12. COMMAND LINE INTERFACE
# ============================================================================

Out = Callable[[str], None]


def _ident(value: str) -> Any:
    """Numeric identifiers become ints, everything else stays a string."""
    return int(value) if str(value).isdigit() else value


def _none_or(value: Optional[str]) -> Optional[str]:
    """Interpret the literal word 'none' as an instruction to clear a field."""
    if value is None:
        return None
    return "" if value.strip().lower() == "none" else value


def _parse_month(text: Optional[str]) -> Tuple[int, int]:
    if not text:
        return today().year, today().month
    match = re.fullmatch(r"(\d{4})-(\d{1,2})", text.strip())
    if not match or not 1 <= int(match.group(2)) <= 12:
        raise ValidationError("Month must look like YYYY-MM.")
    return int(match.group(1)), int(match.group(2))


# ---------------------------------------------------------------------------
# task handlers
# ---------------------------------------------------------------------------

def cmd_task_add(app: App, args: argparse.Namespace, out: Out) -> None:
    task = app.tasks.add(args.title, args.description or "", args.priority, args.due,
                         args.project, args.tags, args.repeat)
    out(f"Added task #{task.id}: {task.title}")


def cmd_task_list(app: App, args: argparse.Namespace, out: Out) -> None:
    status = ["*"] if args.all else (args.status or None)
    tasks = app.tasks.list(status=status, project=args.project, tag=args.tag,
                           min_priority=parse_priority(args.min_priority) if args.min_priority else None,
                           overdue=args.overdue, text=args.search, sort=args.sort, limit=args.limit)
    out(render_tasks(tasks))


def cmd_task_show(app: App, args: argparse.Namespace, out: Out) -> None:
    out(render_task_detail(app.tasks.get(args.id)))


def cmd_task_done(app: App, args: argparse.Namespace, out: Out) -> None:
    for task_id in args.ids:
        done, follow_up = app.tasks.complete(task_id)
        out(f"Completed #{done.id}: {done.title}")
        if follow_up:
            out(f"  next occurrence: #{follow_up.id} due {follow_up.due_date}")


def cmd_task_start(app: App, args: argparse.Namespace, out: Out) -> None:
    task = app.tasks.start(args.id)
    out(f"Started #{task.id}: {task.title}")


def cmd_task_cancel(app: App, args: argparse.Namespace, out: Out) -> None:
    task = app.tasks.cancel(args.id)
    out(f"Cancelled #{task.id}: {task.title}")


def cmd_task_reopen(app: App, args: argparse.Namespace, out: Out) -> None:
    task = app.tasks.reopen(args.id)
    out(f"Reopened #{task.id}: {task.title}")


def cmd_task_edit(app: App, args: argparse.Namespace, out: Out) -> None:
    fields: Dict[str, Any] = {}
    if args.title is not None:
        fields["title"] = args.title
    if args.description is not None:
        fields["description"] = args.description
    if args.priority is not None:
        fields["priority"] = args.priority
    if args.due is not None:
        fields["due"] = _none_or(args.due) or None
    if args.project is not None:
        fields["project"] = _none_or(args.project) or None
    if args.tags is not None:
        fields["tags"] = _none_or(args.tags) or ""
    if args.repeat is not None:
        fields["recurrence"] = _none_or(args.repeat) or None
    if not fields:
        raise ValidationError("Nothing to change. Pass at least one option such as --title or --due.")
    task = app.tasks.update(args.id, **fields)
    out(f"Updated task #{task.id}")
    out(render_task_detail(task))


def cmd_task_rm(app: App, args: argparse.Namespace, out: Out) -> None:
    for task_id in args.ids:
        app.tasks.delete(task_id)
        out(f"Deleted task #{task_id}")


def cmd_task_postpone(app: App, args: argparse.Namespace, out: Out) -> None:
    if args.id is None:
        moved = app.tasks.postpone_overdue(args.days)
        out(f"Postponed {pluralize(len(moved), 'overdue task')} by {args.days} day(s) from today.")
    else:
        task = app.tasks.reschedule(args.id, f"+{args.days}d")
        out(f"Task #{task.id} is now due {task.due_date}")


def cmd_task_today(app: App, args: argparse.Namespace, out: Out) -> None:
    overdue = app.tasks.list(overdue=True, sort="priority")
    if overdue:
        out(render_tasks(overdue, title="Overdue"))
        out("")
    out(render_tasks(app.tasks.due_today(), title="Due today"))


def cmd_task_tags(app: App, args: argparse.Namespace, out: Out) -> None:
    counts = app.tasks.tags.counts()
    out(render_table(["Tag", "Tasks"], [["#" + t, n] for t, n in counts], aligns=["left", "right"],
                     empty="No tags in use."))


def cmd_task_purge(app: App, args: argparse.Namespace, out: Out) -> None:
    removed = app.tasks.purge_completed(args.days)
    out(f"Removed {pluralize(removed, 'finished task')} older than {args.days} days.")


def cmd_task_stats(app: App, args: argparse.Namespace, out: Out) -> None:
    counts = app.tasks.counts_by_status()
    out(bar_chart(list(counts.items()), width=24, formatter=lambda v: str(int(v))))
    out("")
    out("Open tasks by priority:")
    out(bar_chart(list(app.tasks.priority_breakdown().items()), width=24, formatter=lambda v: str(int(v)), color="yellow"))
    average = app.tasks.average_completion_hours()
    if average is not None:
        out("")
        out(f"Average time to finish: {average:.1f} hours")
    series = [c for _, c in app.tasks.completion_by_day(14)]
    out("Last 14 days: " + sparkline(series))


# ---------------------------------------------------------------------------
# project handlers
# ---------------------------------------------------------------------------

def cmd_project_add(app: App, args: argparse.Namespace, out: Out) -> None:
    project = app.projects.add(args.name, args.color)
    out(f"Created project #{project.id}: {project.name}")


def cmd_project_list(app: App, args: argparse.Namespace, out: Out) -> None:
    rows = []
    for project in app.projects.list(include_archived=args.all):
        info = app.projects.progress(project.id)
        counts = info["counts"]
        rows.append([project.id, paint(project.name, project.color), "archived" if project.archived else "",
                     counts["todo"] + counts["doing"], counts["done"], progress_bar(info["fraction"], 12)])
    out(render_table(["ID", "Project", "State", "Open", "Done", "Progress"], rows,
                     aligns=["right", "left", "left", "right", "right", "left"], empty="No projects yet."))


def cmd_project_rename(app: App, args: argparse.Namespace, out: Out) -> None:
    project = app.projects.rename(_ident(args.project), args.new_name)
    out(f"Renamed project to {project.name}")


def cmd_project_archive(app: App, args: argparse.Namespace, out: Out) -> None:
    project = app.projects.archive(_ident(args.project), not args.undo)
    out(f"Project {project.name} is now {'archived' if project.archived else 'active'}.")


def cmd_project_rm(app: App, args: argparse.Namespace, out: Out) -> None:
    app.projects.delete(_ident(args.project))
    out("Project deleted (its tasks were kept without a project).")


# ---------------------------------------------------------------------------
# note handlers
# ---------------------------------------------------------------------------

def _read_body(args: argparse.Namespace) -> Optional[str]:
    """Body text from --body, --file or '-' meaning standard input."""
    if getattr(args, "file", None):
        with open(args.file, "r", encoding="utf-8") as handle:
            return handle.read()
    body = getattr(args, "body", None)
    if body == "-":
        return sys.stdin.read()
    return body


def cmd_note_add(app: App, args: argparse.Namespace, out: Out) -> None:
    note = app.notes.add(args.title, _read_body(args) or "", args.tags, args.pin)
    out(f"Created note #{note.id}: {note.title}")


def cmd_note_list(app: App, args: argparse.Namespace, out: Out) -> None:
    notes = app.notes.list(tag=args.tag, pinned_only=args.pinned, limit=args.limit)
    rows = [[n.id, ("* " if n.pinned else "") + n.title, " ".join("#" + t for t in n.tags),
             n.word_count, n.updated_at[:10]] for n in notes]
    out(render_table(["ID", "Title", "Tags", "Words", "Updated"], rows,
                     aligns=["right", "left", "left", "right", "left"], empty="No notes yet."))


def cmd_note_show(app: App, args: argparse.Namespace, out: Out) -> None:
    note = app.notes.get(_ident(args.note))
    out(render_note(note, app.notes.backlinks(note.id)))


def cmd_note_edit(app: App, args: argparse.Namespace, out: Out) -> None:
    note = app.notes.update(_ident(args.note), title=args.title, body=_read_body(args), tags=args.tags)
    out(f"Updated note #{note.id}: {note.title}")


def cmd_note_append(app: App, args: argparse.Namespace, out: Out) -> None:
    note = app.notes.append(_ident(args.note), args.text)
    out(f"Appended to note #{note.id} ({pluralize(note.word_count, 'word')} now)")


def cmd_note_pin(app: App, args: argparse.Namespace, out: Out) -> None:
    note = app.notes.pin(_ident(args.note), not args.undo)
    out(f"Note {note.title!r} is {'pinned' if note.pinned else 'no longer pinned'}.")


def cmd_note_rm(app: App, args: argparse.Namespace, out: Out) -> None:
    app.notes.delete(_ident(args.note))
    out("Note deleted.")


def cmd_note_search(app: App, args: argparse.Namespace, out: Out) -> None:
    results = app.notes.search(args.query, limit=args.limit)
    rows = [[n.id, n.title, truncate(app.notes.snippet(n, args.query), 52), f"{score:.1f}"] for n, score in results]
    out(render_table(["ID", "Title", "Match", "Score"], rows, aligns=["right", "left", "left", "right"],
                     empty="No matching notes."))


def cmd_note_links(app: App, args: argparse.Namespace, out: Out) -> None:
    note = app.notes.get(_ident(args.note))
    out(f"{note.title} links to: " + (", ".join(note.links) or "(nothing)"))
    out("Linked from: " + (", ".join(n.title for n in app.notes.backlinks(note.id)) or "(nothing)"))


def cmd_note_check(app: App, args: argparse.Namespace, out: Out) -> None:
    broken = app.notes.broken_links()
    orphans = app.notes.orphans()
    out(render_table(["Note", "Missing link"], broken, title="Broken links", empty="No broken links."))
    out("")
    out("Orphans: " + (", ".join(n.title for n in orphans) or "none"))


def cmd_note_stats(app: App, args: argparse.Namespace, out: Out) -> None:
    stats = app.notes.stats()
    out(f"Notes: {stats['count']} ({stats['pinned']} pinned)")
    out(f"Words: {stats['total_words']} total, {stats['average_words']:.1f} average")
    if stats["longest"]:
        out(f"Longest note: {stats['longest']}")
    if stats["tags"]:
        out("")
        out(bar_chart([("#" + t, n) for t, n in stats["tags"][:10]], width=20, formatter=lambda v: str(int(v))))


# ---------------------------------------------------------------------------
# expense handlers
# ---------------------------------------------------------------------------

def cmd_expense_add(app: App, args: argparse.Namespace, out: Out) -> None:
    expense = app.expenses.add(args.amount, args.category, args.desc or "", args.date, args.method)
    out(f"Recorded expense #{expense.id}: {app.expenses.money(expense.amount_cents)} on {expense.category}")
    for item in app.expenses.budget_status(expense.day.year, expense.day.month):
        if item["category"] == expense.category and item["remaining"] < 0:
            out(paint(f"Warning: over the {expense.category} budget by "
                      f"{app.expenses.money(-item['remaining'])}.", "red"))


def cmd_expense_list(app: App, args: argparse.Namespace, out: Out) -> None:
    start = end = None
    if args.month:
        year, month = _parse_month(args.month)
        start, end = month_bounds(year, month)
    expenses = app.expenses.list(start, end, args.category, args.search, args.limit)
    out(render_expenses(app.expenses, expenses))
    if expenses:
        out(f"\n{pluralize(len(expenses), 'expense')}, total {app.expenses.money(sum(e.amount_cents for e in expenses))}")


def cmd_expense_edit(app: App, args: argparse.Namespace, out: Out) -> None:
    fields = {key: value for key, value in (
        ("amount", args.amount), ("category", args.category), ("description", args.desc),
        ("date", args.date), ("method", args.method)) if value is not None}
    if not fields:
        raise ValidationError("Nothing to change.")
    expense = app.expenses.update(args.id, **fields)
    out(f"Updated expense #{expense.id}")


def cmd_expense_rm(app: App, args: argparse.Namespace, out: Out) -> None:
    app.expenses.delete(args.id)
    out(f"Deleted expense #{args.id}")


def cmd_expense_report(app: App, args: argparse.Namespace, out: Out) -> None:
    year, month = _parse_month(args.month)
    out(render_expense_report(app, year, month))


def cmd_expense_forecast(app: App, args: argparse.Namespace, out: Out) -> None:
    info = app.expenses.month_forecast()
    exp = app.expenses
    out(f"Spent so far:      {exp.money(info['spent'])} over {info['elapsed_days']} days")
    out(f"Daily average:     {exp.money(int(info['daily_average']))}")
    out(f"Projected total:   {exp.money(info['projected'])} for {info['days_in_month']} days")


def cmd_expense_budget(app: App, args: argparse.Namespace, out: Out) -> None:
    if args.action == "set":
        if not args.category or args.amount is None:
            raise ValidationError("Usage: expense budget set CATEGORY AMOUNT")
        budget = app.expenses.set_budget(args.category, args.amount)
        out(f"Budget for {budget.category}: {app.expenses.money(budget.monthly_cents)} per month")
    elif args.action == "rm":
        if not args.category:
            raise ValidationError("Usage: expense budget rm CATEGORY")
        out("Budget removed." if app.expenses.remove_budget(args.category) else "No such budget.")
    else:
        rows = []
        for item in app.expenses.budget_status():
            rows.append([item["category"], app.expenses.money(item["budget"]), app.expenses.money(item["spent"]),
                         app.expenses.money(item["remaining"]), progress_bar(item["fraction"], 14)])
        out(render_table(["Category", "Budget", "Spent", "Left", "Used"], rows,
                         aligns=["left", "right", "right", "right", "left"], empty="No budgets set."))


def cmd_expense_import(app: App, args: argparse.Namespace, out: Out) -> None:
    with open(args.file, "r", encoding="utf-8") as handle:
        count = app.expenses.import_csv(handle.read())
    out(f"Imported {pluralize(count, 'expense')}.")


def cmd_expense_merchants(app: App, args: argparse.Namespace, out: Out) -> None:
    rows = [[name, times, app.expenses.money(total)] for name, times, total in app.expenses.merchants(args.count)]
    out(render_table(["Description", "Times", "Total"], rows, aligns=["left", "right", "right"],
                     empty="No described expenses yet."))


# ---------------------------------------------------------------------------
# habit handlers
# ---------------------------------------------------------------------------

def cmd_habit_add(app: App, args: argparse.Namespace, out: Out) -> None:
    habit = app.habits.add(args.name, args.description or "", args.frequency, args.target)
    out(f"Created habit #{habit.id}: {habit.name} ({habit.frequency}, target {habit.target})")


def cmd_habit_list(app: App, args: argparse.Namespace, out: Out) -> None:
    rows = []
    for habit in app.habits.list(include_archived=args.all):
        current, best = app.habits.streaks(habit)
        rate = app.habits.completion_rate(habit, 30)
        rows.append([habit.id, habit.name, habit.frequency, habit.target, current, best, f"{rate * 100:.0f}%"])
    out(render_table(["ID", "Habit", "Frequency", "Target", "Streak", "Best", "30d"], rows,
                     aligns=["right", "left", "left", "right", "right", "right", "right"], empty="No habits yet."))


def cmd_habit_log(app: App, args: argparse.Namespace, out: Out) -> None:
    total = app.habits.log(_ident(args.habit), args.date, args.count)
    habit = app.habits.get(_ident(args.habit))
    current, _ = app.habits.streaks(habit)
    out(f"Logged {habit.name}: {total}/{habit.target} for the day. Current streak: {current}")


def cmd_habit_unlog(app: App, args: argparse.Namespace, out: Out) -> None:
    removed = app.habits.unlog(_ident(args.habit), args.date)
    out("Log removed." if removed else "Nothing was logged for that day.")


def cmd_habit_status(app: App, args: argparse.Namespace, out: Out) -> None:
    out(render_habit_status(app.habits.today_status()))


def cmd_habit_show(app: App, args: argparse.Namespace, out: Out) -> None:
    habit = app.habits.get(_ident(args.habit))
    current, best = app.habits.streaks(habit)
    out(paint(habit.name, "bold") + f"  ({habit.frequency}, target {habit.target})")
    if habit.description:
        out(habit.description)
    out(f"Current streak: {current}   Best streak: {best}")
    out(f"Completion: 7d {app.habits.completion_rate(habit, 7) * 100:.0f}%  "
        f"30d {app.habits.completion_rate(habit, 30) * 100:.0f}%  "
        f"90d {app.habits.completion_rate(habit, 90) * 100:.0f}%")
    out("")
    out(app.habits.heatmap(habit, args.weeks))


def cmd_habit_archive(app: App, args: argparse.Namespace, out: Out) -> None:
    habit = app.habits.archive(_ident(args.habit), not args.undo)
    out(f"Habit {habit.name} is now {'archived' if habit.archived else 'active'}.")


def cmd_habit_rm(app: App, args: argparse.Namespace, out: Out) -> None:
    app.habits.delete(_ident(args.habit))
    out("Habit deleted.")


# ---------------------------------------------------------------------------
# time handlers
# ---------------------------------------------------------------------------

def cmd_time_start(app: App, args: argparse.Namespace, out: Out) -> None:
    entry = app.timers.switch(args.task, args.note or "") if args.switch else app.timers.start(args.task, args.note or "")
    if args.task and app.tasks.get(args.task).status == "todo":
        app.tasks.update(args.task, status="doing")
    out(f"Timer started at {entry.started_at}" + (f" on task #{entry.task_id}" if entry.task_id else ""))


def cmd_time_stop(app: App, args: argparse.Namespace, out: Out) -> None:
    entry = app.timers.stop()
    out(f"Timer stopped. Tracked {human_duration(entry.seconds)}.")


def cmd_time_status(app: App, args: argparse.Namespace, out: Out) -> None:
    entry = app.timers.active()
    if entry is None:
        out("No timer is running.")
    else:
        out(f"Timer running for {human_duration(entry.seconds)} (since {entry.started_at})")


def cmd_time_add(app: App, args: argparse.Namespace, out: Out) -> None:
    entry = app.timers.add_manual(args.minutes, args.task, args.note or "", args.date)
    out(f"Logged {args.minutes} minutes (entry #{entry.id}).")


def cmd_time_list(app: App, args: argparse.Namespace, out: Out) -> None:
    start = today() - dt.timedelta(days=args.days - 1)
    out(render_time_entries(app.timers.list(start, today(), args.task), app.tasks))


def cmd_time_rm(app: App, args: argparse.Namespace, out: Out) -> None:
    app.timers.delete(args.id)
    out("Entry deleted.")


def cmd_time_report(app: App, args: argparse.Namespace, out: Out) -> None:
    out(render_time_report(app, args.days))


def cmd_time_pomodoro(app: App, args: argparse.Namespace, out: Out) -> None:
    pomodoro = PomodoroTimer(app.timers, app.settings, out=out)
    try:
        pomodoro.run(args.task, args.cycles, args.work, args.break_minutes)
    except KeyboardInterrupt:
        if app.timers.active():
            app.timers.stop()
        out("\nPomodoro interrupted; the running session was saved.")


# ---------------------------------------------------------------------------
# report handlers
# ---------------------------------------------------------------------------

def cmd_report_dashboard(app: App, args: argparse.Namespace, out: Out) -> None:
    out(render_dashboard(app))


def cmd_report_week(app: App, args: argparse.Namespace, out: Out) -> None:
    out(render_weekly_review(app))


def cmd_report_calendar(app: App, args: argparse.Namespace, out: Out) -> None:
    year, month = _parse_month(args.month)
    out(render_month_calendar(app, year, month))


def cmd_report_search(app: App, args: argparse.Namespace, out: Out) -> None:
    out(global_search(app, " ".join(args.query)))


# ---------------------------------------------------------------------------
# data and configuration handlers
# ---------------------------------------------------------------------------

def cmd_data_export(app: App, args: argparse.Namespace, out: Out) -> None:
    text = export_json(app) if args.format == "json" else export_csv(app, args.table)
    if args.output:
        with open(args.output, "w", encoding="utf-8", newline="") as handle:
            handle.write(text)
        out(f"Wrote {args.output}")
    else:
        out(text.rstrip("\n"))


def cmd_data_import(app: App, args: argparse.Namespace, out: Out) -> None:
    with open(args.file, "r", encoding="utf-8") as handle:
        added = import_json(app, handle.read())
    if not added:
        out("Nothing new to import.")
    for key, count in sorted(added.items()):
        out(f"  {key}: {count}")


def cmd_data_notes_md(app: App, args: argparse.Namespace, out: Out) -> None:
    paths = export_notes_markdown(app, args.folder)
    out(f"Wrote {pluralize(len(paths), 'markdown file')} to {args.folder}")


def cmd_data_backup(app: App, args: argparse.Namespace, out: Out) -> None:
    out(f"Backup written to {backup_database(app, args.directory)}")


def cmd_data_stats(app: App, args: argparse.Namespace, out: Out) -> None:
    counts = app.db.table_counts()
    out(render_table(["Table", "Rows"], sorted(counts.items()), aligns=["left", "right"]))
    out(f"\nSchema version {app.db.schema_version()}, database: {app.db.path}")


def cmd_config(app: App, args: argparse.Namespace, out: Out) -> None:
    if args.action == "set":
        if not args.key or args.value is None:
            raise ValidationError("Usage: config set KEY VALUE")
        app.settings.set(args.key, args.value)
        out(f"{args.key} = {args.value}")
    elif args.action == "get":
        if not args.key:
            raise ValidationError("Usage: config get KEY")
        out(str(app.settings.get(args.key, "")))
    else:
        out(render_table(["Setting", "Value"], list(app.settings.all().items())))


def cmd_demo(app: App, args: argparse.Namespace, out: Out) -> None:
    target = app if args.populate else App(":memory:")
    seed_demo_data(target)
    if args.populate:
        out("Sample data added to your database.")
    else:
        out(render_dashboard(target))
        out("")
        out(render_tasks(target.tasks.list(), title="Open tasks"))
        out("")
        out(render_expense_report(target))
        target.close()


def cmd_version(app: Optional[App], args: argparse.Namespace, out: Out) -> None:
    out(f"{APP_NAME} {APP_VERSION}")


# ---------------------------------------------------------------------------
# parser construction
# ---------------------------------------------------------------------------

def _command(sub: Any, name: str, handler: Callable[..., None], help_text: str,
             arguments: Sequence[Tuple[Tuple[str, ...], Dict[str, Any]]] = (),
             needs_app: bool = True) -> argparse.ArgumentParser:
    parser = sub.add_parser(name, help=help_text, description=help_text)
    for flags, options in arguments:
        parser.add_argument(*flags, **options)
    parser.set_defaults(handler=handler, needs_app=needs_app)
    return parser


def _arg(*flags: str, **options: Any) -> Tuple[Tuple[str, ...], Dict[str, Any]]:
    return flags, options


def _group(top: Any, name: str, help_text: str) -> Any:
    parser = top.add_parser(name, help=help_text, description=help_text)
    return parser.add_subparsers(dest="action", metavar="ACTION")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="lifedesk",
        description=f"{APP_NAME} {APP_VERSION}: tasks, notes, expenses, habits and time tracking.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog=textwrap.dedent("""\
            examples:
              lifedesk task add "Pay rent" --due eom --priority high
              lifedesk expense add 4.80 -c food -d "coffee beans"
              lifedesk habit log Read
              lifedesk report dashboard
        """),
    )
    parser.add_argument("--db", default=os.environ.get("LIFEDESK_DB", DEFAULT_DB_PATH),
                        help="path to the database file (env: LIFEDESK_DB)")
    parser.add_argument("--no-color", action="store_true", help="disable coloured output")
    top = parser.add_subparsers(dest="command", metavar="COMMAND")

    # ---- tasks
    task = _group(top, "task", "manage tasks")
    _command(task, "add", cmd_task_add, "add a task", [
        _arg("title"), _arg("-d", "--description"), _arg("-p", "--priority", default="normal"),
        _arg("--due", help="today, tomorrow, +3d, friday, 2025-01-31"), _arg("--project"),
        _arg("--tags", default=""), _arg("--repeat", help="daily, weekly, monthly, every:3d")])
    _command(task, "list", cmd_task_list, "list tasks", [
        _arg("--all", action="store_true", help="include finished tasks"),
        _arg("--status", action="append", choices=TASK_STATUSES), _arg("--project"), _arg("--tag"),
        _arg("--min-priority"), _arg("--overdue", action="store_true"), _arg("--search"),
        _arg("--sort", default="due", choices=sorted(TaskRepo.SORTS)), _arg("--limit", type=int)])
    _command(task, "show", cmd_task_show, "show one task", [_arg("id", type=int)])
    _command(task, "done", cmd_task_done, "complete tasks", [_arg("ids", type=int, nargs="+")])
    _command(task, "start", cmd_task_start, "mark a task as in progress", [_arg("id", type=int)])
    _command(task, "cancel", cmd_task_cancel, "cancel a task", [_arg("id", type=int)])
    _command(task, "reopen", cmd_task_reopen, "reopen a task", [_arg("id", type=int)])
    _command(task, "edit", cmd_task_edit, "change a task ('none' clears a field)", [
        _arg("id", type=int), _arg("--title"), _arg("-d", "--description"), _arg("-p", "--priority"),
        _arg("--due"), _arg("--project"), _arg("--tags"), _arg("--repeat")])
    _command(task, "rm", cmd_task_rm, "delete tasks", [_arg("ids", type=int, nargs="+")])
    _command(task, "postpone", cmd_task_postpone, "push a task (or all overdue tasks) forward", [
        _arg("id", type=int, nargs="?"), _arg("--days", type=int, default=1)])
    _command(task, "today", cmd_task_today, "show overdue tasks and tasks due today")
    _command(task, "tags", cmd_task_tags, "list tags in use")
    _command(task, "purge", cmd_task_purge, "delete old finished tasks", [_arg("--days", type=int, default=30)])
    _command(task, "stats", cmd_task_stats, "task statistics")

    # ---- projects
    project = _group(top, "project", "manage projects")
    _command(project, "add", cmd_project_add, "create a project", [
        _arg("name"), _arg("--color", default="blue", choices=ProjectRepo.COLORS)])
    _command(project, "list", cmd_project_list, "list projects", [_arg("--all", action="store_true")])
    _command(project, "rename", cmd_project_rename, "rename a project", [_arg("project"), _arg("new_name")])
    _command(project, "archive", cmd_project_archive, "archive a project", [
        _arg("project"), _arg("--undo", action="store_true")])
    _command(project, "rm", cmd_project_rm, "delete a project", [_arg("project")])

    # ---- notes
    note = _group(top, "note", "manage notes")
    body_args = [_arg("--body", help="text, or '-' to read standard input"), _arg("--file", help="read body from file")]
    _command(note, "add", cmd_note_add, "create a note", [
        _arg("title"), *body_args, _arg("--tags", default=""), _arg("--pin", action="store_true")])
    _command(note, "list", cmd_note_list, "list notes", [
        _arg("--tag"), _arg("--pinned", action="store_true"), _arg("--limit", type=int)])
    _command(note, "show", cmd_note_show, "show a note", [_arg("note")])
    _command(note, "edit", cmd_note_edit, "edit a note", [_arg("note"), _arg("--title"), *body_args, _arg("--tags")])
    _command(note, "append", cmd_note_append, "append text to a note", [_arg("note"), _arg("text")])
    _command(note, "pin", cmd_note_pin, "pin a note", [_arg("note"), _arg("--undo", action="store_true")])
    _command(note, "rm", cmd_note_rm, "delete a note", [_arg("note")])
    _command(note, "search", cmd_note_search, "search notes", [_arg("query"), _arg("--limit", type=int, default=10)])
    _command(note, "links", cmd_note_links, "show links and backlinks", [_arg("note")])
    _command(note, "check", cmd_note_check, "find broken links and orphan notes")
    _command(note, "stats", cmd_note_stats, "note statistics")

    # ---- expenses
    expense = _group(top, "expense", "track spending")
    _command(expense, "add", cmd_expense_add, "record an expense", [
        _arg("amount"), _arg("-c", "--category", default="other"), _arg("-d", "--desc"),
        _arg("--date"), _arg("--method", default="card", choices=ExpenseRepo.PAYMENT_METHODS)])
    _command(expense, "list", cmd_expense_list, "list expenses", [
        _arg("--month", help="YYYY-MM"), _arg("-c", "--category"), _arg("--search"), _arg("--limit", type=int)])
    _command(expense, "edit", cmd_expense_edit, "edit an expense", [
        _arg("id", type=int), _arg("--amount"), _arg("-c", "--category"), _arg("-d", "--desc"),
        _arg("--date"), _arg("--method", choices=ExpenseRepo.PAYMENT_METHODS)])
    _command(expense, "rm", cmd_expense_rm, "delete an expense", [_arg("id", type=int)])
    _command(expense, "report", cmd_expense_report, "monthly spending report", [_arg("--month", help="YYYY-MM")])
    _command(expense, "forecast", cmd_expense_forecast, "project this month's total")
    _command(expense, "budget", cmd_expense_budget, "set, remove or list budgets", [
        _arg("action", nargs="?", default="list", choices=("set", "rm", "list")),
        _arg("category", nargs="?"), _arg("amount", nargs="?")])
    _command(expense, "import", cmd_expense_import, "import expenses from CSV", [_arg("file")])
    _command(expense, "merchants", cmd_expense_merchants, "most frequent descriptions", [
        _arg("--count", type=int, default=5)])

    # ---- habits
    habit = _group(top, "habit", "track habits")
    _command(habit, "add", cmd_habit_add, "create a habit", [
        _arg("name"), _arg("-d", "--description"), _arg("--frequency", default="daily", choices=HABIT_FREQUENCIES),
        _arg("--target", type=int, default=1)])
    _command(habit, "list", cmd_habit_list, "list habits with streaks", [_arg("--all", action="store_true")])
    _command(habit, "log", cmd_habit_log, "log a habit", [
        _arg("habit"), _arg("--date"), _arg("--count", type=int, default=1)])
    _command(habit, "unlog", cmd_habit_unlog, "remove a day's log", [_arg("habit"), _arg("--date")])
    _command(habit, "status", cmd_habit_status, "today's habits")
    _command(habit, "show", cmd_habit_show, "streaks and heatmap", [_arg("habit"), _arg("--weeks", type=int, default=12)])
    _command(habit, "archive", cmd_habit_archive, "archive a habit", [
        _arg("habit"), _arg("--undo", action="store_true")])
    _command(habit, "rm", cmd_habit_rm, "delete a habit", [_arg("habit")])

    # ---- time tracking
    timer = _group(top, "time", "track time")
    _command(timer, "start", cmd_time_start, "start a timer", [
        _arg("--task", type=int), _arg("--note"), _arg("--switch", action="store_true", help="stop any running timer first")])
    _command(timer, "stop", cmd_time_stop, "stop the running timer")
    _command(timer, "status", cmd_time_status, "show the running timer")
    _command(timer, "add", cmd_time_add, "log time manually", [
        _arg("minutes", type=int), _arg("--task", type=int), _arg("--note"), _arg("--date")])
    _command(timer, "list", cmd_time_list, "list time entries", [
        _arg("--days", type=int, default=7), _arg("--task", type=int)])
    _command(timer, "rm", cmd_time_rm, "delete an entry", [_arg("id", type=int)])
    _command(timer, "report", cmd_time_report, "time report", [_arg("--days", type=int, default=7)])
    _command(timer, "pomodoro", cmd_time_pomodoro, "run a pomodoro session", [
        _arg("--task", type=int), _arg("--cycles", type=int, default=1), _arg("--work", type=int),
        _arg("--break", dest="break_minutes", type=int)])

    # ---- reports
    report = _group(top, "report", "dashboards and reviews")
    _command(report, "dashboard", cmd_report_dashboard, "overview of everything")
    _command(report, "week", cmd_report_week, "weekly review")
    _command(report, "calendar", cmd_report_calendar, "month calendar with due dates", [_arg("--month")])
    _command(report, "search", cmd_report_search, "search across everything", [_arg("query", nargs="+")])

    # ---- data
    data = _group(top, "data", "export, import and backup")
    _command(data, "export", cmd_data_export, "export to JSON or CSV", [
        _arg("--format", default="json", choices=("json", "csv")),
        _arg("--table", default="tasks", choices=("tasks", "notes", "expenses", "habits", "time")),
        _arg("-o", "--output")])
    _command(data, "import", cmd_data_import, "import a JSON export", [_arg("file")])
    _command(data, "notes-md", cmd_data_notes_md, "write notes as markdown files", [_arg("folder")])
    _command(data, "backup", cmd_data_backup, "copy the database file", [_arg("--directory")])
    _command(data, "stats", cmd_data_stats, "row counts for every table")

    # ---- misc
    _command(top, "config", cmd_config, "view or change settings", [
        _arg("action", nargs="?", default="list", choices=("list", "get", "set")),
        _arg("key", nargs="?"), _arg("value", nargs="?")])
    _command(top, "demo", cmd_demo, "tour with sample data (in memory unless --populate)", [
        _arg("--populate", action="store_true", help="add the sample data to your real database")],
        needs_app=False)
    _command(top, "version", cmd_version, "print the version", needs_app=False)
    return parser


def run_cli(argv: Optional[Sequence[str]] = None, app: Optional[App] = None, out: Out = print) -> int:
    """Parse *argv* and run a command. Returns a process exit code."""
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.no_color:
        set_color(False)
    handler = getattr(args, "handler", None)
    if handler is None:
        group = getattr(args, "command", None)
        if group is None:
            return run_cli(["report", "dashboard"], app, out)
        parser.parse_args([group, "--help"])  # prints help for the group and exits
        return 2
    owns_app = False
    if args.needs_app and app is None:
        app = App(args.db)
        owns_app = True
    elif not args.needs_app and app is None and getattr(args, "populate", False):
        app = App(args.db)
        owns_app = True
    try:
        handler(app, args, out)
        return 0
    except LifeDeskError as exc:
        print(paint(f"error: {exc}", "red"), file=sys.stderr)
        return 1
    except (OSError, json.JSONDecodeError) as exc:
        print(paint(f"error: {exc}", "red"), file=sys.stderr)
        return 1
    finally:
        if owns_app and app is not None:
            app.close()


# ============================================================================
# 13. DEMO DATA
# ============================================================================

def seed_demo_data(app: App) -> None:
    """Populate the database with a realistic few weeks of activity."""
    projects = {"Home": "green", "Work": "blue", "Learning": "magenta"}
    for name, color in projects.items():
        if not app.db.query_one("SELECT 1 FROM projects WHERE name = ?", (name,)):
            app.projects.add(name, color)

    sample_tasks = [
        ("Renew passport", "Book the appointment online first.", "high", "+5d", "Home", "admin,travel", None),
        ("Write quarterly report", "Collect numbers from finance.", "urgent", "tomorrow", "Work", "writing", None),
        ("Review pull requests", "", "normal", "today", "Work", "code", "daily"),
        ("Water the plants", "", "low", "today", "Home", "chores", "every:3d"),
        ("Finish Python course module 4", "", "normal", "+8d", "Learning", "study,python", None),
        ("Pay electricity bill", "", "high", "-2d", "Home", "admin,bills", "monthly"),
        ("Plan team offsite", "Venue, agenda, budget.", "normal", "+14d", "Work", "planning", None),
        ("Read chapter on databases", "", "low", None, "Learning", "study", None),
    ]
    for title, desc, priority, due, project, tags, repeat in sample_tasks:
        app.tasks.add(title, desc, priority, due, project, tags, repeat)
    finished = app.tasks.add("Buy groceries", priority="normal", due="-1d", project="Home", tags="chores")
    app.tasks.update(finished.id, status="done")
    started = app.tasks.list(text="quarterly")[0]
    app.tasks.start(started.id)

    app.notes.add("Roadmap", "Q1: ship the importer.\nQ2: mobile app.\nSee [[Ideas]] and [[Reading list]].",
                  "work,planning", pinned=True)
    app.notes.add("Ideas", "Habit stacking with the pomodoro timer.\nExpense categories by tag.\nBack to [[Roadmap]].",
                  "idea")
    app.notes.add("Reading list", "Designing Data-Intensive Applications\nThe Pragmatic Programmer\n"
                  "Atomic Habits - linked to [[Habits]].", "books,learning")
    app.notes.add("Meeting notes 2025", "Decisions: weekly demos, shared roadmap, no meetings on Fridays.", "work")

    random_state = 7

    def pseudo(n: int) -> int:
        nonlocal random_state
        random_state = (random_state * 1103515245 + 12345) & 0x7FFFFFFF
        return random_state % n

    categories = [("food", 4, 25), ("transport", 3, 18), ("entertainment", 8, 40),
                  ("shopping", 10, 70), ("utilities", 40, 90), ("health", 12, 45)]
    descriptions = {"food": ["Lunch", "Groceries", "Coffee beans", "Dinner out"],
                    "transport": ["Bus pass", "Fuel", "Taxi"],
                    "entertainment": ["Cinema", "Streaming", "Concert"],
                    "shopping": ["Shoes", "Books", "Headphones"],
                    "utilities": ["Electricity", "Internet", "Water"],
                    "health": ["Pharmacy", "Gym", "Dentist"]}
    for offset in range(45, -1, -1):
        day = today() - dt.timedelta(days=offset)
        for category, base, spread in categories:
            if pseudo(100) < (35 if category != "utilities" else 4):
                amount = base + pseudo(spread)
                cents = amount * 100 + pseudo(100)
                description = descriptions[category][pseudo(len(descriptions[category]))]
                app.expenses.add(cents / 100, category, description, day, "card" if pseudo(3) else "cash")
    app.expenses.add(310.00, "shopping", "Winter coat", today() - dt.timedelta(days=3))
    app.expenses.set_budget("food", 250)
    app.expenses.set_budget("entertainment", 80)
    app.expenses.set_budget("shopping", 200)

    daily = app.habits.add("Read 20 pages", "Before bed.", "daily", 1)
    weekdays = app.habits.add("Morning run", "Easy pace.", "weekdays", 1)
    weekly = app.habits.add("Call family", "", "weekly", 2)
    water = app.habits.add("Drink water", "Glasses per day.", "daily", 6)
    for offset in range(30, -1, -1):
        day = today() - dt.timedelta(days=offset)
        if offset > 0 and pseudo(100) < 85:
            app.habits.log(daily.id, day)
        if day.weekday() < 5 and pseudo(100) < 70:
            app.habits.log(weekdays.id, day)
        if day.weekday() in (2, 6) and pseudo(100) < 80:
            app.habits.log(weekly.id, day)
        if pseudo(100) < 60:
            app.habits.log(water.id, day, 4 + pseudo(4))
    app.habits.log(daily.id, today() - dt.timedelta(days=1))

    work_tasks = app.tasks.list(project="Work")
    for offset in range(6, -1, -1):
        day = today() - dt.timedelta(days=offset)
        for _ in range(1 + pseudo(2)):
            task = work_tasks[pseudo(len(work_tasks))]
            app.timers.add_manual(30 + 15 * pseudo(8), task.id, "focus block", day)
    app.settings.set("currency", "$")


# ============================================================================
# 14. ENTRY POINT
# ============================================================================

def main(argv: Optional[Sequence[str]] = None) -> int:
    try:
        return run_cli(argv)
    except KeyboardInterrupt:
        print("\nInterrupted.", file=sys.stderr)
        return 130
    except BrokenPipeError:
        return 0


if __name__ == "__main__":
    sys.exit(main())
