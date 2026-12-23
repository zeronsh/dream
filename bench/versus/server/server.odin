package main

import "core:net"
import "core:os"
import "core:strconv"
import http "sources:odin-http"

main :: proc() {
	port, _ := strconv.parse_int(os.args[1])
	cores, _ := strconv.parse_int(os.args[2])
	s: http.Server
	router: http.Router
	http.router_init(&router)
	defer http.router_destroy(&router)
	http.route_get(&router, "/plaintext", http.handler(proc(req: ^http.Request, res: ^http.Response) {
		http.respond_plain(res, "Hello, World!")
	}))
	opts := http.Default_Server_Opts
	opts.thread_count = cores
	_ = http.listen_and_serve(&s, http.router_handler(&router), net.Endpoint{address = net.IP4_Loopback, port = port}, opts)
}
