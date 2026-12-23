#define _CRT_SECURE_NO_WARNINGS
#define WIN32_LEAN_AND_MEAN
#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <wchar.h>

#pragma comment(lib, "ws2_32")
#pragma comment(lib, "synchronization")

static BOOL(WINAPI *random_bytes)(BYTE *bytes, SIZE_T size);

#define LINE "a line of text of forty bytes, no more.\n"
#define IS(name) (!strcmp(what, name))
#define TIMES for (size_t i = 0; i < reps; i++)
#define SHARED (FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE)

static void need(int ok, const char *what) {
    if (!ok) {
        fprintf(stderr, "%s: %lu\n", what, GetLastError());
        exit(1);
    }
}

static HANDLE opened(const wchar_t *path, DWORD flags) {
    HANDLE h = CreateFileW(path, GENERIC_READ, SHARED, 0, OPEN_EXISTING, flags, 0);
    need(h != INVALID_HANDLE_VALUE, "open");
    return h;
}

static HANDLE created(const wchar_t *path) {
    HANDLE h = CreateFileW(path, GENERIC_WRITE, SHARED, 0, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, 0);
    need(h != INVALID_HANDLE_VALUE, "create");
    return h;
}

static uint64_t size_of(HANDLE h) {
    LARGE_INTEGER size;
    need(GetFileSizeEx(h, &size), "size");
    return size.QuadPart;
}

static void write_all(HANDLE h, const char *at, size_t size) {
    DWORD n;
    need(WriteFile(h, at, (DWORD)size, &n, 0) && n == size, "write");
}

static size_t load(const wchar_t *path, char **bytes) {
    HANDLE h = opened(path, 0);
    size_t size = size_of(h);
    static char small[65536];
    *bytes = size < sizeof small ? small : VirtualAlloc(0, size + 1, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    DWORD n = 0;
    need(ReadFile(h, *bytes, (DWORD)size + 1, &n, 0), "read");
    CloseHandle(h);
    return n;
}

static void drop(char *bytes, size_t size) {
    if (size >= 65536) VirtualFree(bytes, 0, MEM_RELEASE);
}

static void save(const wchar_t *path, const char *bytes, size_t size) {
    HANDLE h = created(path);
    write_all(h, bytes, size);
    CloseHandle(h);
}

struct text {
    const wchar_t *at;
    size_t len;
};

static int by_name(const void *a, const void *b) {
    const struct text *x = a, *y = b;
    int c = wmemcmp(x->at, y->at, x->len < y->len ? x->len : y->len);
    return c ? c : (x->len > y->len) - (x->len < y->len);
}

static uint64_t block[65536 / 8];

static size_t list(const wchar_t *path) {
    static struct text all[4096];
    static wchar_t names[1 << 18];
    wchar_t *to = names;
    size_t count = 0;
    HANDLE h = CreateFileW(path, FILE_LIST_DIRECTORY, SHARED, 0, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, 0);
    while (GetFileInformationByHandleEx(h, FileFullDirectoryInfo, block, sizeof block)) {
        for (FILE_FULL_DIR_INFO *e = (void *)block;; e = (void *)((char *)e + e->NextEntryOffset)) {
            size_t len = e->FileNameLength / 2;
            if (!(e->FileName[0] == '.' && (len == 1 || (len == 2 && e->FileName[1] == '.')))) {
                memcpy(to, e->FileName, len * 2);
                all[count++] = (struct text){to, len};
                to += len;
            }
            if (!e->NextEntryOffset) break;
        }
    }
    CloseHandle(h);
    qsort(all, count, sizeof *all, by_name);
    return count;
}

static void visit(wchar_t *path, size_t end, uint64_t *sum) {
    uint64_t here[32768 / 8];
    HANDLE h = CreateFileW(path, FILE_LIST_DIRECTORY, SHARED, 0, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, 0);
    need(h != INVALID_HANDLE_VALUE, "folder");
    while (GetFileInformationByHandleEx(h, FileFullDirectoryInfo, here, sizeof here)) {
        for (FILE_FULL_DIR_INFO *e = (void *)here;; e = (void *)((char *)e + e->NextEntryOffset)) {
            size_t len = e->FileNameLength / 2;
            if (!(e->FileName[0] == '.' && (len == 1 || (len == 2 && e->FileName[1] == '.')))) {
                if (e->FileAttributes & FILE_ATTRIBUTE_DIRECTORY) {
                    path[end] = '\\';
                    memcpy(path + end + 1, e->FileName, len * 2);
                    path[end + 1 + len] = 0;
                    visit(path, end + 1 + len, sum);
                    path[end] = 0;
                } else ++*sum;
            }
            if (!e->NextEntryOffset) break;
        }
    }
    CloseHandle(h);
}

static uint64_t read_lines(const wchar_t *path) {
    static char bytes[65536 + 4096];
    uint64_t sum = 0;
    size_t have = 0;
    DWORD n;
    HANDLE h = opened(path, 0);
    while (ReadFile(h, bytes + have, 65536, &n, 0) && n) {
        char *at = bytes, *end = bytes + have + n, *stop;
        while ((stop = memchr(at, '\n', end - at))) sum += stop - at, at = stop + 1;
        have = end - at;
        memmove(bytes, at, have);
    }
    CloseHandle(h);
    return sum + have;
}

static uint64_t files(const char *what, size_t reps, const char *folder) {
    wchar_t small[1024], large[1024], made[1024], other[1024], path[1024];
    swprintf(small, 1024, L"%hs\\small", folder);
    swprintf(large, 1024, L"%hs\\large", folder);
    swprintf(made, 1024, L"%hs\\made.best", folder);
    swprintf(other, 1024, L"%hs\\other.best", folder);
    uint64_t sum = 0;
    char *bytes;
    if (IS("open_close")) TIMES CloseHandle(opened(small, 0));
    else if (IS("stat")) TIMES {
        WIN32_FILE_ATTRIBUTE_DATA about;
        GetFileAttributesExW(small, GetFileExInfoStandard, &about);
        sum += about.nFileSizeLow;
    }
    else if (IS("stat_missing")) TIMES sum += GetFileAttributesW(L"C:\\no\\such\\file") != INVALID_FILE_ATTRIBUTES;
    else if (IS("stat_open")) {
        HANDLE h = opened(small, 0);
        TIMES sum += size_of(h);
    } else if (IS("read_at_64")) {
        HANDLE h = opened(large, 0);
        char some[64];
        TIMES {
            OVERLAPPED at = {.Offset = (DWORD)(i % 1000 * 64)};
            DWORD n;
            ReadFile(h, some, 64, &n, &at);
            sum += n;
        }
    } else if (IS("read_blocks")) TIMES {
        HANDLE h = opened(large, 0);
        DWORD n;
        while (ReadFile(h, block, sizeof block, &n, 0) && n) sum += n;
        CloseHandle(h);
    }
    else if (IS("load_small") || IS("load_large")) TIMES {
        size_t size = load(IS("load_small") ? small : large, &bytes);
        sum += size;
        drop(bytes, size);
    }
    else if (IS("cat")) TIMES {
        size_t size = load(small, &bytes);
        write_all(GetStdHandle(STD_OUTPUT_HANDLE), bytes, size);
        drop(bytes, size);
    }
    else if (IS("save_small")) TIMES save(made, "twenty bytes of text", 20);
    else if (IS("save_large")) {
        size_t size = load(large, &bytes);
        TIMES save(made, bytes, size);
    } else if (IS("copy_small")) TIMES CopyFileW(small, made, 0);
    else if (IS("copy_large")) TIMES CopyFileW(large, made, 0);
    else if (IS("map_large")) TIMES {
        HANDLE h = opened(large, 0);
        size_t size = size_of(h);
        HANDLE m = CreateFileMappingW(h, 0, PAGE_READONLY, 0, 0, 0);
        unsigned char *p = MapViewOfFile(m, FILE_MAP_READ, 0, 0, 0);
        CloseHandle(m);
        CloseHandle(h);
        for (size_t k = 0; k < size; k += 4096) sum += p[k];
        UnmapViewOfFile(p);
    }
    else if (IS("create_remove")) TIMES CloseHandle(created(made)), DeleteFileW(made);
    else if (IS("rename")) {
        save(made, "x", 1);
        TIMES MoveFileExW(made, other, MOVEFILE_REPLACE_EXISTING), MoveFileExW(other, made, MOVEFILE_REPLACE_EXISTING);
    } else if (IS("folder")) {
        swprintf(path, 1024, L"%hs\\folder.best", folder);
        TIMES CreateDirectoryW(path, 0), RemoveDirectoryW(path);
    } else if (IS("list")) {
        swprintf(path, 1024, L"%hs\\many", folder);
        TIMES sum += list(path);
    } else if (IS("walk")) {
        swprintf(path, 1024, L"%hs\\tree", folder);
        TIMES visit(path, wcslen(path), &sum);
    } else if (IS("read_lines")) {
        swprintf(path, 1024, L"%hs\\lines", folder);
        TIMES sum += read_lines(path);
    } else if (IS("write_lines")) TIMES {
        char *bytes = (char *)block;
        size_t used = 0, size = sizeof LINE - 1;
        HANDLE h = created(made);
        for (int k = 0; k < 100000; k++) {
            if (used + size > sizeof block) write_all(h, bytes, used), used = 0;
            memcpy(bytes + used, LINE, size), used += size;
        }
        write_all(h, bytes, used);
        CloseHandle(h);
    }
    else need(0, what);
    return sum;
}

static SOCKET open_socket(int kind) {
    SOCKET s = WSASocketW(AF_INET, kind, 0, 0, 0, WSA_FLAG_OVERLAPPED | WSA_FLAG_NO_HANDLE_INHERIT);
    need(s != INVALID_SOCKET, "socket");
    int on = 1;
    if (kind == SOCK_STREAM) setsockopt(s, IPPROTO_TCP, TCP_NODELAY, (void *)&on, 4);
    return s;
}

static struct sockaddr_in at_local(SOCKET s, int waiting) {
    struct sockaddr_in at = {.sin_family = AF_INET};
    at.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    int len = sizeof at;
    need(!bind(s, (void *)&at, len), "bind");
    if (waiting) need(!listen(s, SOMAXCONN), "listen");
    getsockname(s, (void *)&at, &len);
    return at;
}

static void send_all(SOCKET s, const char *at, int len) {
    while (len) {
        int n = send(s, at, len, 0);
        need(n > 0, "send");
        at += n, len -= n;
    }
}

static void receive_all(SOCKET s, char *at, int len) {
    while (len) {
        int n = recv(s, at, len, 0);
        need(n > 0, "recv");
        at += n, len -= n;
    }
}

static uint64_t network(const char *what, size_t reps) {
    uint64_t sum = 0;
    static char bytes[65536];
    WSADATA data;
    WSAStartup(0x202, &data);
    memset(bytes, 7, sizeof bytes);
    if (IS("udp_echo")) {
        SOCKET near_ = open_socket(SOCK_DGRAM), far_ = open_socket(SOCK_DGRAM);
        at_local(near_, 0);
        struct sockaddr_in to = at_local(far_, 0), from;
        TIMES {
            int len = sizeof from;
            sendto(near_, bytes, 64, 0, (void *)&to, sizeof to);
            recvfrom(far_, bytes, 64, 0, (void *)&from, &len);
            sendto(far_, bytes, 64, 0, (void *)&from, len);
            len = sizeof from;
            sum += recvfrom(near_, bytes, 64, 0, (void *)&from, &len);
        }
        return sum;
    }
    SOCKET listener = open_socket(SOCK_STREAM);
    struct sockaddr_in at = at_local(listener, 1);
    if (IS("tcp_accept")) {
        TIMES {
            SOCKET near_ = open_socket(SOCK_STREAM);
            need(!connect(near_, (void *)&at, sizeof at), "connect");
            SOCKET far_ = accept(listener, 0, 0);
            closesocket(near_);
            closesocket(far_);
        }
        return 0;
    }
    SOCKET near_ = open_socket(SOCK_STREAM);
    need(!connect(near_, (void *)&at, sizeof at), "connect");
    SOCKET far_ = accept(listener, 0, 0);
    if (IS("tcp_echo")) TIMES {
        send_all(near_, bytes, 64);
        receive_all(far_, bytes, 64);
        send_all(far_, bytes, 64);
        receive_all(near_, bytes, 64);
        sum += bytes[0];
    }
    if (IS("tcp_bulk")) TIMES {
        send_all(near_, bytes, 65536);
        receive_all(far_, bytes, 65536);
        sum += bytes[0];
    }
    return sum;
}

static struct {
    __declspec(align(64)) volatile LONG round;
    __declspec(align(64)) volatile LONG left;
    __declspec(align(64)) volatile LONG sleeping;
    uint64_t from[64], to[64];
    uint64_t more;
    size_t workers;
} team;

static void share(size_t k) {
    for (size_t i = 64 * k / team.workers; i < 64 * (k + 1) / team.workers; i++) team.to[i] = team.from[i] + team.more;
}

static DWORD WINAPI worker(void *k) {
    LONG seen = 0;
    for (;;) {
        for (int spins = 0; team.round == seen; spins++) {
            if (spins > 2000) {
                InterlockedIncrement(&team.sleeping);
                WaitOnAddress(&team.round, &seen, 4, INFINITE);
                InterlockedDecrement(&team.sleeping);
                spins = 0;
            }
        }
        seen++;
        share((size_t)k);
        if (!InterlockedDecrement(&team.left)) WakeByAddressSingle((void *)&team.left);
    }
}

static uint64_t parallel(size_t reps) {
    SYSTEM_INFO about;
    GetSystemInfo(&about);
    team.workers = about.dwNumberOfProcessors;
    uint64_t sum = 0;
    for (size_t i = 0; i < 64; i++) team.from[i] = i;
    for (size_t k = 1; k < team.workers; k++) CreateThread(0, 0, worker, (void *)k, 0, 0);
    TIMES {
        team.more = i;
        team.left = (LONG)team.workers - 1;
        InterlockedIncrement(&team.round);
        if (team.sleeping) WakeByAddressAll((void *)&team.round);
        share(0);
        LONG n;
        for (int spins = 0; (n = team.left); spins++)
            if (spins > 2000) WaitOnAddress(&team.left, &n, 4, INFINITE);
        sum += team.to[63];
    }
    return sum;
}

static DWORD finished(PROCESS_INFORMATION *child) {
    DWORD code;
    WaitForSingleObject(child->hProcess, INFINITE);
    GetExitCodeProcess(child->hProcess, &code);
    CloseHandle(child->hProcess);
    return code;
}

static DWORD WINAPI drain(void *pipe) {
    char bytes[4096];
    DWORD n, sum = 0;
    while (ReadFile(pipe, bytes, sizeof bytes, &n, 0) && n) sum += n;
    CloseHandle(pipe);
    return sum;
}

static uint64_t captured(wchar_t *program, wchar_t *command, DWORD *code) {
    SECURITY_ATTRIBUTES shared = {sizeof shared, 0, 1};
    HANDLE out[2], err[2], in = CreateFileW(L"NUL", GENERIC_READ, SHARED, &shared, OPEN_EXISTING, 0, 0);
    need(CreatePipe(&out[0], &out[1], 0, 0) && CreatePipe(&err[0], &err[1], 0, 0), "pipe");
    SetHandleInformation(out[1], HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT);
    SetHandleInformation(err[1], HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT);
    HANDLE given[3] = {in, out[1], err[1]};
    char list[128];
    SIZE_T size = sizeof list;
    STARTUPINFOEXW start = {.StartupInfo = {.cb = sizeof start, .dwFlags = STARTF_USESTDHANDLES, .hStdInput = in, .hStdOutput = out[1], .hStdError = err[1]}, .lpAttributeList = (void *)list};
    InitializeProcThreadAttributeList(start.lpAttributeList, 1, 0, &size);
    UpdateProcThreadAttribute(start.lpAttributeList, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, given, sizeof given, 0, 0);
    PROCESS_INFORMATION child;
    need(CreateProcessW(program, command, 0, 0, 1, EXTENDED_STARTUPINFO_PRESENT, 0, 0, &start.StartupInfo, &child), "process");
    CloseHandle(child.hThread), CloseHandle(in), CloseHandle(out[1]), CloseHandle(err[1]);
    HANDLE other = CreateThread(0, 0, drain, err[0], 0, 0);
    DWORD sum = drain(out[0]);
    WaitForSingleObject(other, INFINITE);
    CloseHandle(other);
    *code = finished(&child);
    return sum;
}

static uint64_t children(const char *what, size_t reps, const char *folder) {
    wchar_t program[1024], command[1100];
    swprintf(program, 1024, IS("capture_echo") ? L"%hs\\echo.exe" : L"%hs\\true.exe", folder);
    uint64_t sum = 0;
    DWORD code;
    TIMES {
        swprintf(command, 1100, IS("capture_echo") ? L"\"%ls\" hello" : L"\"%ls\"", program);
        if (IS("start_true")) {
            STARTUPINFOW start = {.cb = sizeof start};
            PROCESS_INFORMATION child;
            need(CreateProcessW(program, command, 0, 0, 0, 0, 0, 0, &start, &child), "process");
            CloseHandle(child.hThread);
            sum += !finished(&child);
        } else sum += captured(program, command, &code);
    }
    return sum;
}

static uint64_t next(uint64_t *s) {
    uint64_t sum = s[0] + s[3], result = (sum << 23 | sum >> 41) + s[0], t = s[1] << 17;
    s[2] ^= s[0], s[3] ^= s[1], s[1] ^= s[2], s[0] ^= s[3], s[2] ^= t;
    s[3] = s[3] << 45 | s[3] >> 19;
    return result;
}

int main(int count, char **args) {
    const char *what = args[1];
    size_t reps = strtoul(args[2], 0, 10);
    uint64_t sum = 0;
    LARGE_INTEGER t;
    FILETIME f;
    LARGE_INTEGER per, from, to;
    QueryPerformanceFrequency(&per);
    QueryPerformanceCounter(&from);
    if (strstr("random_16", what)) random_bytes = (void *)GetProcAddress(LoadLibraryA("bcryptprimitives"), "ProcessPrng");
    if (IS("none")) {}
    else if (IS("now")) TIMES QueryPerformanceCounter(&t), sum += t.QuadPart;
    else if (IS("time")) TIMES GetSystemTimePreciseAsFileTime(&f), sum += f.dwLowDateTime;
    else if (IS("recent")) TIMES sum += GetTickCount64();
    else if (IS("random_16")) {
        unsigned char bytes[16];
        TIMES sum += random_bytes(bytes, 16) + bytes[0];
    } else if (IS("rand")) {
        uint64_t s[4];
        random_bytes((void *)s, 32);
        TIMES sum += next(s);
    } else if (IS("env")) TIMES sum += GetEnvironmentVariableW(L"PATH", (void *)block, sizeof block / 2);
    else if (IS("print_lines")) {
        char *bytes = (char *)block;
        size_t used = 0, size = sizeof LINE - 1;
        HANDLE out = GetStdHandle(STD_OUTPUT_HANDLE);
        TIMES {
            if (used + size > sizeof block) write_all(out, bytes, used), used = 0;
            memcpy(bytes + used, LINE, size), used += size;
        }
        write_all(out, bytes, used);
    } else if (IS("error_lines")) TIMES write_all(GetStdHandle(STD_ERROR_HANDLE), LINE, sizeof LINE - 1);
    else if (strstr("run_true start_true capture_echo", what)) sum = children(what, reps, args[3]);
    else if (IS("parallel")) sum = parallel(reps);
    else if (IS("memory_1m") || IS("memory_64m")) {
        size_t size = IS("memory_1m") ? 1 << 20 : 1 << 26;
        char *p = VirtualAlloc(0, size, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
        TIMES memset(p, (int)i, size), sum += ((volatile char *)p)[size / 2];
    } else if (strstr("tcp_accept tcp_echo tcp_bulk udp_echo", what)) sum = network(what, reps);
    else sum = files(what, reps, args[3]);
    QueryPerformanceCounter(&to);
    if (sum == 1) fprintf(stderr, "one\n");
    return 0;
}
