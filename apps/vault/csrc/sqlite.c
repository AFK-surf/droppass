#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <time.h>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <unistd.h>
#endif

#include <sqlite3.h>
#include <string.h>

// One bounded idle slot plus active checkout counter and shutdown gate.
static sqlite3 *idle_db;
static int active_checkouts;
static int db_shutdown_closed;

void droppass_sqlite_reset_shutdown_for_test(void) {
    if (sqlite3_initialize() != SQLITE_OK) return;
    sqlite3_mutex *lock = sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_APP1);
    sqlite3_mutex_enter(lock);
    db_shutdown_closed = 0;
    sqlite3_mutex_leave(lock);
}

static void droppass_sleep_ms(int ms) {
#ifdef _WIN32
    Sleep((DWORD)ms);
#else
    struct timespec ts;
    ts.tv_sec = ms / 1000;
    ts.tv_nsec = (long)(ms % 1000) * 1000000L;
    nanosleep(&ts, NULL);
#endif
}

static sqlite3 *exchange_idle(sqlite3 *next) {
    if (sqlite3_initialize() != SQLITE_OK) return NULL;
    sqlite3_mutex *lock = sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_APP1);
    sqlite3_mutex_enter(lock);
    sqlite3 *previous = idle_db;
    idle_db = next;
    sqlite3_mutex_leave(lock);
    return previous;
}

void droppass_sqlite_flush(void) {
    sqlite3_close(exchange_idle(NULL));
}

int droppass_sqlite_close_for_shutdown(int64_t timeout_ms) {
    if (sqlite3_initialize() != SQLITE_OK) return SQLITE_ERROR;
    sqlite3_mutex *lock = sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_APP1);
    int64_t waited = 0;
    for (;;) {
        sqlite3_mutex_enter(lock);
        if (active_checkouts > 0) {
            sqlite3_mutex_leave(lock);
            if (waited >= timeout_ms) return SQLITE_BUSY;
            droppass_sleep_ms(10);
            waited += 10;
            continue;
        }
        sqlite3 *db = idle_db;
        idle_db = NULL;
        db_shutdown_closed = 1;
        sqlite3_mutex_leave(lock);
        if (!db) return SQLITE_OK;
        int rc = sqlite3_close(db);
        if (rc == SQLITE_OK) return SQLITE_OK;
        if (rc == SQLITE_BUSY) {
            sqlite3_mutex_enter(lock);
            db_shutdown_closed = 0;
            if (!idle_db) {
                idle_db = db;
                db = NULL;
            }
            sqlite3_mutex_leave(lock);
            if (db) sqlite3_close(db);
            if (waited >= timeout_ms) return SQLITE_BUSY;
            droppass_sleep_ms(10);
            waited += 10;
            continue;
        }
        return rc;
    }
}

void droppass_sqlite_release(sqlite3 *db) {
    sqlite3_mutex *lock = sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_APP1);
    if (!sqlite3_get_autocommit(db)) {
        sqlite3_close(db);
        sqlite3_mutex_enter(lock);
        if (active_checkouts > 0) active_checkouts--;
        sqlite3_mutex_leave(lock);
        return;
    }
    sqlite3_mutex_enter(lock);
    if (active_checkouts > 0) active_checkouts--;
    sqlite3 *previous = idle_db;
    idle_db = db;
    sqlite3_mutex_leave(lock);
    sqlite3_close(previous);
}

sqlite3 *droppass_sqlite_open(const char *path) {
    if (sqlite3_initialize() != SQLITE_OK) return NULL;
    sqlite3_mutex *lock = sqlite3_mutex_alloc(SQLITE_MUTEX_STATIC_APP1);
    sqlite3_mutex_enter(lock);
    if (db_shutdown_closed) {
        sqlite3_mutex_leave(lock);
        return NULL;
    }
    sqlite3 *db = idle_db;
    idle_db = NULL;
    active_checkouts++;
    sqlite3_mutex_leave(lock);
    if (db) {
        int moved = 0;
        if (!strcmp(sqlite3_db_filename(db, "main"), path) &&
            sqlite3_file_control(db, "main", SQLITE_FCNTL_HAS_MOVED, &moved) == SQLITE_OK && !moved)
            return db;
        sqlite3_close(db);
    }
    int flags = SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_NOFOLLOW;
    if (sqlite3_open_v2(path, &db, flags, NULL) != SQLITE_OK) {
        sqlite3_close(db);
        sqlite3_mutex_enter(lock);
        if (active_checkouts > 0) active_checkouts--;
        sqlite3_mutex_leave(lock);
        return NULL;
    }
    sqlite3_busy_timeout(db, 5000);
    // Some filesystems cannot support WAL. Keep their default journal.
    sqlite3_exec(db, "PRAGMA journal_mode=WAL", NULL, NULL, NULL);
    const char *schema =
        "PRAGMA synchronous=NORMAL;"
        "CREATE TABLE IF NOT EXISTS records("
        "collection TEXT NOT NULL, id TEXT NOT NULL, value BLOB NOT NULL,"
        "PRIMARY KEY(collection,id)) WITHOUT ROWID;"
        "CREATE TABLE IF NOT EXISTS streamed_blobs("
        "id TEXT NOT NULL UNIQUE, value BLOB NOT NULL)";
    if (sqlite3_exec(db, schema, NULL, NULL, NULL) != SQLITE_OK) {
        sqlite3_close(db);
        sqlite3_mutex_enter(lock);
        if (active_checkouts > 0) active_checkouts--;
        sqlite3_mutex_leave(lock);
        return NULL;
    }
    return db;
}

sqlite3_stmt *droppass_sqlite_prepare(sqlite3 *db, const char *sql) {
    sqlite3_stmt *statement = NULL;
    if (sqlite3_prepare_v2(db, sql, -1, &statement, NULL) != SQLITE_OK) return NULL;
    return statement;
}

int droppass_sqlite_text(sqlite3_stmt *statement, int index, const char *text, int length) {
    return sqlite3_bind_text(statement, index, text, length, SQLITE_TRANSIENT) == SQLITE_OK;
}

int droppass_sqlite_blob(sqlite3_stmt *statement, int index, const void *data, int length) {
    return sqlite3_bind_blob(statement, index, data, length, SQLITE_TRANSIENT) == SQLITE_OK;
}

int droppass_sqlite_step(sqlite3_stmt *statement) {
    int result = sqlite3_step(statement);
    if (result == SQLITE_ROW) return 1;
    return result == SQLITE_DONE ? 0 : -1;
}

int64_t droppass_unix_seconds(void) {
    return (int64_t)time(NULL);
}

int64_t droppass_unix_milliseconds(void) {
    struct timespec now;
    if (timespec_get(&now, TIME_UTC) != TIME_UTC) return droppass_unix_seconds() * 1000;
    return (int64_t)now.tv_sec * 1000 + now.tv_nsec / 1000000;
}

int droppass_format_local_date(int64_t seconds, int mode, char *buffer, int capacity) {
    static const char *months[] = {
        "Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"
    };
    struct tm date;
    time_t timestamp = (time_t)seconds;
    if ((int64_t)timestamp != seconds) return 0;
#ifdef _WIN32
    if (localtime_s(&date, &timestamp) != 0) return 0;
#else
    if (!localtime_r(&timestamp, &date)) return 0;
#endif
    if (mode == 2) {
        int written = snprintf(buffer, capacity, "%s %d", months[date.tm_mon], date.tm_mday);
        return written > 0 && written < capacity;
    }
    int hour = date.tm_hour % 12;
    if (hour == 0) hour = 12;
    const char *period = date.tm_hour < 12 ? "AM" : "PM";
    int written = mode == 1
        ? snprintf(buffer, capacity, "%s %d, %d, %d:%02d %s", months[date.tm_mon], date.tm_mday,
                   date.tm_year + 1900, hour, date.tm_min, period)
        : snprintf(buffer, capacity, "%s %d, %d:%02d %s", months[date.tm_mon], date.tm_mday,
                   hour, date.tm_min, period);
    return written > 0 && written < capacity;
}

/* Copy an already-verified ciphertext file without building an in-memory
 * SQLite value. The caller owns the enclosing SQLite transaction. */
int droppass_sqlite_import_blob(sqlite3 *db, const char *id, int id_len,
                               const char *path, int64_t length) {
    int rc = SQLITE_ERROR;
    sqlite3_stmt *statement = NULL;
    sqlite3_blob *blob = NULL;
    FILE *file = fopen(path, "rb");
    if (!file) return 0;
    const char *sql =
        "INSERT INTO streamed_blobs(id,value) VALUES (?,?) "
        "ON CONFLICT(id) DO UPDATE SET value=excluded.value RETURNING rowid";
    if (sqlite3_prepare_v2(db, sql, -1, &statement, NULL) != SQLITE_OK ||
        sqlite3_bind_text(statement, 1, id, id_len, SQLITE_TRANSIENT) != SQLITE_OK ||
        sqlite3_bind_zeroblob64(statement, 2, (sqlite3_uint64)length) != SQLITE_OK ||
        sqlite3_step(statement) != SQLITE_ROW) goto done;
    sqlite3_int64 rowid = sqlite3_column_int64(statement, 0);
    if (sqlite3_step(statement) != SQLITE_DONE) goto done;
    if (sqlite3_blob_open(db, "main", "streamed_blobs", "value", rowid, 1, &blob) != SQLITE_OK) goto done;

    /* One SQLite database page per read; the byte count is not a file limit. */
    sqlite3_stmt *page = NULL;
    if (sqlite3_prepare_v2(db, "PRAGMA page_size", -1, &page, NULL) != SQLITE_OK) goto done;
    int page_size = sqlite3_step(page) == SQLITE_ROW ? sqlite3_column_int(page, 0) : 0;
    sqlite3_finalize(page);
    if (page_size <= 0 || sqlite3_blob_bytes(blob) != length) goto done;
    unsigned char *buffer = sqlite3_malloc(page_size);
    if (!buffer) goto done;
    rc = SQLITE_OK;
    for (int offset = 0; offset < length;) {
        int count = length - offset < page_size ? (int)(length - offset) : page_size;
        if (fread(buffer, 1, (size_t)count, file) != (size_t)count ||
            sqlite3_blob_write(blob, buffer, count, offset) != SQLITE_OK) {
            rc = SQLITE_IOERR;
            break;
        }
        offset += count;
    }
    if (rc == SQLITE_OK && (fgetc(file) != EOF || ferror(file))) rc = SQLITE_IOERR;
    sqlite3_free(buffer);
done:
    if (blob && sqlite3_blob_close(blob) != SQLITE_OK) rc = SQLITE_IOERR;
    if (statement) sqlite3_finalize(statement);
    if (fclose(file) != 0) rc = SQLITE_IOERR;
    return rc == SQLITE_OK;
}
