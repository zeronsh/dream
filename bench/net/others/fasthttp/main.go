package main

import (
	"encoding/json"
	"log"
	"os"
	"strconv"
	"strings"

	"github.com/valyala/fasthttp"
)

type message struct {
	Message string `json:"message"`
}

func main() {
	blocks := map[string][]byte{}
	for _, n := range []int{1024, 65536, 1048576} {
		blocks["/bytes/"+strconv.Itoa(n)] = []byte(strings.Repeat("x", n))
	}
	server := &fasthttp.Server{
		MaxRequestBodySize: 64 << 20,
		Handler: func(c *fasthttp.RequestCtx) {
			switch path := string(c.Path()); path {
			case "/plaintext":
				c.SetContentType("text/plain")
				c.SetBodyString("Hello, World!")
			case "/json":
				body, _ := json.Marshal(message{"Hello, World!"})
				c.SetContentType("application/json")
				c.SetBody(body)
			case "/upload":
				c.SetContentType("text/plain")
				c.SetBodyString(strconv.Itoa(len(c.PostBody())))
			default:
				c.SetContentType("application/octet-stream")
				c.Response.SetBodyRaw(blocks[path])
			}
		},
	}
	go func() {
		log.Fatal(server.ListenAndServeTLS(":"+os.Args[2], os.Args[3]+"/cert.pem", os.Args[3]+"/key.pem"))
	}()
	log.Fatal(server.ListenAndServe(":" + os.Args[1]))
}
