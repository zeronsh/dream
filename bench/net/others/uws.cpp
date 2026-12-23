#include "App.h"
struct Data {};
int main(int argc, char **argv) {
    int port = atoi(argv[1]);
    uWS::App().ws<Data>("/*", {
        .compression = uWS::DISABLED, .maxPayloadLength = 16 << 20, .idleTimeout = 120, .maxBackpressure = 64 << 20,
        .message = [](auto *ws, std::string_view m, uWS::OpCode op) { ws->send(m, op, false); }
    }).get("/plaintext", [](auto *res, auto *) { res->end("Hello, World!"); })
    .listen("127.0.0.1", port, [](auto *t) { if (!t) exit(1); }).run();
}
