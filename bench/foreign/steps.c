#include <sqlite3.h>
#include <stdio.h>
#include <time.h>
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }
int main(void) {
    sqlite3 *db;
    sqlite3_stmt *s;
    if (sqlite3_open_v2(":memory:", &db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE | SQLITE_OPEN_FULLMUTEX, NULL)) return 1;
    sqlite3_exec(db, "create table t(id integer primary key, name text, x real); begin", 0, 0, 0);
    double t = now();
    sqlite3_prepare_v2(db, "insert into t values(?, ?, ?)", -1, &s, NULL);
    for (int i = 0; i < 1000000; i++) {
        char name[32];
        int n = snprintf(name, sizeof name, "name %d", i);
        sqlite3_reset(s);
        sqlite3_bind_int64(s, 1, i);
        sqlite3_bind_text(s, 2, name, n, SQLITE_TRANSIENT);
        sqlite3_bind_double(s, 3, i * 0.5);
        if (sqlite3_step(s) != SQLITE_DONE) return 1;
    }
    sqlite3_finalize(s);
    printf("insert %.1f ms\n", now() - t);
    for (int k = 0; k < 3; k++) {
        t = now();
        sqlite3_prepare_v2(db, "select id, name, x from t", -1, &s, NULL);
        long long ids = 0, bytes = 0;
        double xs = 0;
        while (sqlite3_step(s) == SQLITE_ROW) {
            if (sqlite3_column_type(s, 0) == SQLITE_INTEGER) ids += sqlite3_column_int64(s, 0);
            if (sqlite3_column_type(s, 1) == SQLITE_TEXT && sqlite3_column_blob(s, 1)) bytes += sqlite3_column_bytes(s, 1);
            if (sqlite3_column_type(s, 2) == SQLITE_FLOAT) xs += sqlite3_column_double(s, 2);
        }
        sqlite3_finalize(s);
        printf("select %.1f ms %lld %lld %.0f\n", now() - t, ids, bytes, xs);
    }
    sqlite3_close(db);
}
