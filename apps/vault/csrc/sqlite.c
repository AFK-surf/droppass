#include <stddef.h>
#include <stdint.h>
#include <time.h>

#include <sqlite3.h>

sqlite3 *droppass_sqlite_open(const char *path) {
    sqlite3 *db = NULL;
    int flags = SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_NOFOLLOW;
    if (sqlite3_open_v2(path, &db, flags, NULL) != SQLITE_OK) {
        sqlite3_close(db);
        return NULL;
    }
    const char *schema =
        "CREATE TABLE IF NOT EXISTS records("
        "collection TEXT NOT NULL, id TEXT NOT NULL, value BLOB NOT NULL,"
        "PRIMARY KEY(collection,id)) WITHOUT ROWID";
    if (sqlite3_exec(db, schema, NULL, NULL, NULL) != SQLITE_OK) {
        sqlite3_close(db);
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
