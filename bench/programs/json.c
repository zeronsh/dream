#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const char *at;
    size_t len;
} Str;

typedef struct {
    double x, y;
} Position;

typedef struct {
    Str street;
    uint32_t number;
    Position position;
} Address;

typedef struct {
    uint64_t id;
    Str name, email;
    bool active;
    double balance;
    Str *tags;
    size_t tag_count;
    Address home;
} Account;

typedef struct {
    char *at;
    size_t len, cap;
} Out;

typedef struct {
    const char *at, *end;
} Reader;

static void *checked(void *p) {
    if (!p) exit(1);
    return p;
}

static void broken(void) {
    puts("broken");
    exit(1);
}

static void put(Out *o, const char *text, size_t n) {
    if (o->cap - o->len < n) {
        o->cap = o->cap * 2 > o->len + n ? o->cap * 2 : o->len + n;
        o->at = checked(realloc(o->at, o->cap));
    }
    memcpy(o->at + o->len, text, n);
    o->len += n;
}

static void put_text(Out *o, const char *text) {
    put(o, text, strlen(text));
}

static void put_int(Out *o, uint64_t n) {
    char digits[24];
    put(o, digits, snprintf(digits, sizeof digits, "%lu", n));
}

static void put_float(Out *o, double x) {
    char digits[40];
    int n = 0;
    for (int precision = 15; precision <= 17; precision++) {
        n = snprintf(digits, sizeof digits, "%.*g", precision, x);
        if (strtod(digits, NULL) == x) break;
    }
    if (n == (int)strspn(digits, "-0123456789")) {
        memcpy(digits + n, ".0", 2);
        n += 2;
    }
    put(o, digits, n);
}

static void put_string(Out *o, Str s) {
    put(o, "\"", 1);
    size_t plain = 0;
    for (size_t i = 0; i < s.len; i++) {
        uint8_t b = s.at[i];
        if (b >= 0x20 && b != '"' && b != '\\') continue;
        put(o, s.at + plain, i - plain);
        plain = i + 1;
        char escape[8];
        if (b == '"' || b == '\\')
            snprintf(escape, sizeof escape, "\\%c", b);
        else if (b == '\n')
            strcpy(escape, "\\n");
        else if (b == '\r')
            strcpy(escape, "\\r");
        else if (b == '\t')
            strcpy(escape, "\\t");
        else
            snprintf(escape, sizeof escape, "\\u%04x", b);
        put_text(o, escape);
    }
    put(o, s.at + plain, s.len - plain);
    put(o, "\"", 1);
}

static void put_account(Out *o, const Account *a) {
    put_text(o, "{\"id\":");
    put_int(o, a->id);
    put_text(o, ",\"name\":");
    put_string(o, a->name);
    put_text(o, ",\"email\":");
    put_string(o, a->email);
    put_text(o, a->active ? ",\"active\":true,\"balance\":" : ",\"active\":false,\"balance\":");
    put_float(o, a->balance);
    put_text(o, ",\"tags\":[");
    for (size_t i = 0; i < a->tag_count; i++) {
        if (i > 0) put(o, ",", 1);
        put_string(o, a->tags[i]);
    }
    put_text(o, "],\"home\":{\"street\":");
    put_string(o, a->home.street);
    put_text(o, ",\"number\":");
    put_int(o, a->home.number);
    put_text(o, ",\"position\":{\"x\":");
    put_float(o, a->home.position.x);
    put_text(o, ",\"y\":");
    put_float(o, a->home.position.y);
    put_text(o, "}}}");
}

static Out to_json(const Account *list, size_t count) {
    Out o = {0};
    put(&o, "[", 1);
    for (size_t i = 0; i < count; i++) {
        if (i > 0) put(&o, ",", 1);
        put_account(&o, &list[i]);
    }
    put(&o, "]", 1);
    put(&o, "", 1);
    o.len--;
    return o;
}

static char peek(Reader *r) {
    while (r->at < r->end && (*r->at == ' ' || *r->at == '\n' || *r->at == '\r' || *r->at == '\t')) r->at++;
    return r->at < r->end ? *r->at : 0;
}

static void expect(Reader *r, char c) {
    if (peek(r) != c) broken();
    r->at++;
}

static bool more(Reader *r, bool *first, char end) {
    if (peek(r) == end) {
        r->at++;
        return false;
    }
    if (!*first) expect(r, ',');
    *first = false;
    return true;
}

static size_t put_utf8(char *out, uint32_t c) {
    if (c < 0x80) {
        out[0] = c;
        return 1;
    }
    if (c < 0x800) {
        out[0] = 0xc0 | c >> 6;
        out[1] = 0x80 | (c & 63);
        return 2;
    }
    out[0] = 0xe0 | c >> 12;
    out[1] = 0x80 | (c >> 6 & 63);
    out[2] = 0x80 | (c & 63);
    return 3;
}

static Str string(Reader *r) {
    expect(r, '"');
    const char *start = r->at, *p = start;
    while (p < r->end && *p != '"' && *p != '\\' && (uint8_t)*p >= 0x20) p++;
    if (p == r->end || (uint8_t)*p < 0x20) broken();
    if (*p == '"') {
        r->at = p + 1;
        return (Str){start, p - start};
    }
    const char *close = p;
    while (close < r->end && *close != '"') close += *close == '\\' ? 2 : 1;
    if (close >= r->end) broken();
    char *text = checked(malloc(close - start));
    size_t n = p - start;
    memcpy(text, start, n);
    while (p < close) {
        if (*p != '\\') {
            text[n++] = *p++;
            continue;
        }
        char c = p[1];
        p += 2;
        switch (c) {
            case 'n': text[n++] = '\n'; break;
            case 'r': text[n++] = '\r'; break;
            case 't': text[n++] = '\t'; break;
            case 'b': text[n++] = '\b'; break;
            case 'f': text[n++] = '\f'; break;
            case '"':
            case '\\':
            case '/': text[n++] = c; break;
            case 'u': {
                if (close - p < 4) broken();
                char hex[5] = {p[0], p[1], p[2], p[3], 0};
                n += put_utf8(text + n, strtoul(hex, NULL, 16));
                p += 4;
                break;
            }
            default: broken();
        }
    }
    r->at = close + 1;
    return (Str){text, n};
}

static uint64_t integer(Reader *r) {
    char c = peek(r);
    if (c < '0' || c > '9') broken();
    uint64_t n = 0;
    while (r->at < r->end && *r->at >= '0' && *r->at <= '9') {
        if (__builtin_mul_overflow(n, 10, &n) || __builtin_add_overflow(n, *r->at - '0', &n)) broken();
        r->at++;
    }
    return n;
}

static double number(Reader *r) {
    peek(r);
    char *end;
    double x = strtod(r->at, &end);
    if (end == r->at) broken();
    r->at = end;
    return x;
}

static bool boolean(Reader *r) {
    peek(r);
    if (r->end - r->at >= 4 && !memcmp(r->at, "true", 4)) {
        r->at += 4;
        return true;
    }
    if (r->end - r->at < 5 || memcmp(r->at, "false", 5)) broken();
    r->at += 5;
    return false;
}

static bool is(Str s, const char *name) {
    return s.len == strlen(name) && !memcmp(s.at, name, s.len);
}

static Position position(Reader *r) {
    Position p = {0};
    int seen = 0;
    expect(r, '{');
    for (bool first = true; more(r, &first, '}');) {
        Str name = string(r);
        expect(r, ':');
        if (is(name, "x"))
            p.x = number(r), seen |= 1;
        else if (is(name, "y"))
            p.y = number(r), seen |= 2;
        else
            broken();
    }
    if (seen != 3) broken();
    return p;
}

static Address address(Reader *r) {
    Address a = {0};
    int seen = 0;
    expect(r, '{');
    for (bool first = true; more(r, &first, '}');) {
        Str name = string(r);
        expect(r, ':');
        if (is(name, "street"))
            a.street = string(r), seen |= 1;
        else if (is(name, "number"))
            a.number = integer(r), seen |= 2;
        else if (is(name, "position"))
            a.position = position(r), seen |= 4;
        else
            broken();
    }
    if (seen != 7) broken();
    return a;
}

static void tags(Reader *r, Account *a) {
    size_t cap = 0;
    expect(r, '[');
    for (bool first = true; more(r, &first, ']');) {
        if (a->tag_count == cap) {
            cap = cap ? cap * 2 : 4;
            a->tags = checked(realloc(a->tags, cap * sizeof(Str)));
        }
        a->tags[a->tag_count++] = string(r);
    }
}

static Account account(Reader *r) {
    Account a = {0};
    int seen = 0;
    expect(r, '{');
    for (bool first = true; more(r, &first, '}');) {
        Str name = string(r);
        expect(r, ':');
        if (is(name, "id"))
            a.id = integer(r), seen |= 1;
        else if (is(name, "name"))
            a.name = string(r), seen |= 2;
        else if (is(name, "email"))
            a.email = string(r), seen |= 4;
        else if (is(name, "active"))
            a.active = boolean(r), seen |= 8;
        else if (is(name, "balance"))
            a.balance = number(r), seen |= 16;
        else if (is(name, "tags"))
            tags(r, &a), seen |= 32;
        else if (is(name, "home"))
            a.home = address(r), seen |= 64;
        else
            broken();
    }
    if (seen != 127) broken();
    return a;
}

static Account *parse(const char *text, size_t len, size_t *count) {
    Reader r = {text, text + len};
    Account *list = NULL;
    size_t n = 0, cap = 0;
    expect(&r, '[');
    for (bool first = true; more(&r, &first, ']');) {
        if (n == cap) {
            cap = cap ? cap * 2 : 4;
            list = checked(realloc(list, cap * sizeof(Account)));
        }
        list[n++] = account(&r);
    }
    if (peek(&r)) broken();
    *count = n;
    return list;
}

static uint64_t roll(uint64_t *state, uint64_t sides) {
    *state = *state * 6364136223846793005u + 1442695040888963407u;
    return (*state >> 33) % sides;
}

static Str lit(const char *s) {
    return (Str){s, strlen(s)};
}

static Account *accounts(size_t count) {
    static const char *const names[8] = {"Ada", "Grace", "Edsger", "Barbara", "Donald", "Tony", "Leslie", "Frances"};
    static const char *const kinds[6] = {"admin", "staff", "beta", "partner", "trial", "archived \"old\""};
    uint64_t dice = 11;
    Account *list = checked(malloc((count + 1) * sizeof(Account)));
    for (size_t id = 0; id < count; id++) {
        Account a = {.id = id};
        a.name = lit(names[roll(&dice, 8)]);
        a.tag_count = roll(&dice, 4);
        a.tags = checked(malloc((a.tag_count + 1) * sizeof(Str)));
        for (size_t i = 0; i < a.tag_count; i++) a.tags[i] = lit(kinds[roll(&dice, 6)]);
        a.balance = roll(&dice, 1000000) / 100.0;
        a.home.street = lit("Main Street");
        a.home.number = roll(&dice, 300);
        a.home.position.x = roll(&dice, 36000) / 100.0 - 180.0;
        a.home.position.y = roll(&dice, 18000) / 100.0 - 90.0;
        char *email = checked(malloc(48));
        a.email = (Str){email, snprintf(email, 48, "%s%zu@example.com", a.name.at, id)};
        a.active = roll(&dice, 2) == 1;
        list[id] = a;
    }
    return list;
}

int main(int argc, char **argv) {
    size_t count = argc > 1 ? strtoul(argv[1], 0, 10) : 100000;
    Account *made = accounts(count);
    Out text = to_json(made, count);
    for (size_t i = 0; i < count; i++) {
        free((char *)made[i].email.at);
        free(made[i].tags);
    }
    free(made);
    double total = 0;
    size_t tag_total = 0, east = 0, length = 0;
    for (int round = 0; round < 4; round++) {
        size_t n;
        Account *parsed = parse(text.at, text.len, &n);
        for (size_t i = 0; i < n; i++) {
            if (parsed[i].active) total += parsed[i].balance;
            tag_total += parsed[i].tag_count;
            if (parsed[i].home.position.x > 0) east++;
        }
        Out again = to_json(parsed, n);
        length += again.len;
        free(again.at);
        for (size_t i = 0; i < n; i++) free(parsed[i].tags);
        free(parsed);
    }
    printf("%zu %.2f %zu %zu\n", length, total, tag_total, east);
}
