"use strict";

const { spawn } = require("child_process");
const { StringDecoder } = require("string_decoder");

const CANCELLED = -32800;

class Client {
  constructor(command, args, options, handlers) {
    this.handlers = handlers;
    this.pending = new Map();
    this.count = 0;
    this.closed = false;
    this.input = Buffer.alloc(0);
    this.process = spawn(command, args, { ...options, stdio: ["pipe", "pipe", "pipe"] });
    this.process.stdout.on("data", (data) => this.receive(data));
    const problems = new StringDecoder("utf8");
    this.process.stderr.on("data", (data) => handlers.log(problems.write(data)));
    this.process.stdin.on("error", () => {});
    this.process.on("error", (error) => this.close(error.message));
    this.process.on("close", (code, signal) => this.close(`it ended with ${signal ?? code}`));
  }

  close(reason) {
    if (this.closed) return;
    this.closed = true;
    for (const { reject } of this.pending.values()) reject(new Error(reason));
    this.pending.clear();
    this.handlers.closed(reason);
  }

  receive(data) {
    this.input = Buffer.concat([this.input, data]);
    for (;;) {
      const end = this.input.indexOf("\r\n\r\n");
      if (end < 0) return;
      const length = /content-length:\s*(\d+)/i.exec(this.input.toString("latin1", 0, end));
      const start = end + 4;
      const stop = start + Number(length ? length[1] : 0);
      if (this.input.length < stop) return;
      const body = this.input.toString("utf8", start, stop);
      this.input = this.input.subarray(stop);
      this.message(JSON.parse(body));
    }
  }

  message(message) {
    if (message.method === undefined) {
      const waiting = this.pending.get(message.id);
      if (!waiting) return;
      this.pending.delete(message.id);
      if (message.error) waiting.reject(Object.assign(new Error(message.error.message), { code: message.error.code }));
      else waiting.resolve(message.result);
    } else if (message.id === undefined) {
      this.handlers.notification(message.method, message.params);
    } else {
      this.write({ id: message.id, result: this.handlers.request(message.method, message.params) ?? null });
    }
  }

  write(message) {
    if (this.closed || !this.process.stdin.writable) return;
    const body = JSON.stringify({ jsonrpc: "2.0", ...message });
    this.process.stdin.write(`Content-Length: ${Buffer.byteLength(body)}\r\n\r\n${body}`);
  }

  notify(method, params) {
    this.write({ method, params });
  }

  request(method, params, cancellation) {
    if (this.closed) return Promise.reject(new Error("the language server is not running"));
    const id = ++this.count;
    const answer = new Promise((resolve, reject) => this.pending.set(id, { resolve, reject }));
    this.write({ id, method, params });
    const listener = cancellation?.onCancellationRequested(() => this.notify("$/cancelRequest", { id }));
    return answer.finally(() => listener?.dispose());
  }

  async stop() {
    if (this.closed) return;
    const late = setTimeout(() => this.process.kill(), 2000);
    try {
      await this.request("shutdown", null);
      this.notify("exit", null);
    } catch {
      this.process.kill();
    }
    await new Promise((done) => (this.process.exitCode === null && this.process.signalCode === null ? this.process.once("close", done) : done()));
    clearTimeout(late);
  }
}

module.exports = { Client, CANCELLED };
