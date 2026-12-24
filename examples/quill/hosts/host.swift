import Foundation
import CQuill

struct Problem: Error { let text: String }

final class Quill {
    private let at = quill_new()!
    deinit { quill_free(at) }
    private func check(_ code: Int32) throws {
        if code == 0 { return }
        var size = 0
        let why = quill_problem(at, &size)!
        throw Problem(text: String(decoding: UnsafeRawBufferPointer(start: why, count: size), as: UTF8.self))
    }
    func define(_ name: String, _ takes: UInt32, _ call: @escaping @convention(c) (UnsafePointer<Double>?, Int, UnsafeMutablePointer<UInt8>?) -> Double) {
        quill_define(at, name, name.utf8.count, takes, HostCall(call: call, user: nil))
    }
    func load(_ source: String) throws { try check(quill_load(at, source, source.utf8.count)) }
    func show(_ source: String) throws -> String {
        var (shown, size): (UnsafePointer<CChar>?, Int) = (nil, 0)
        try check(quill_show(at, source, source.utf8.count, &shown, &size))
        return String(decoding: UnsafeRawBufferPointer(start: shown, count: size), as: UTF8.self)
    }
    func call(_ name: String, _ given: Double...) throws -> Double {
        var answer = 0.0
        try check(quill_call(at, name, name.utf8.count, given, given.count, &answer))
        return answer
    }
}

let q = Quill()
q.define("round", 1) { given, _, _ in (given![0] + 0.5).rounded(.down) }
try q.load(String(contentsOfFile: CommandLine.arguments[1], encoding: .utf8))
let (fib, area, shown) = (try q.call("fib", 20), try q.call("area", 2.5, 1.7), try q.show("greeting + \" Zoë\""))
precondition(fib == 6765 && area == 4.3 && shown == "hello Zoë")
do {
    try q.load("1 +")
    preconditionFailure("not refused")
} catch let p as Problem {
    precondition(p.text == "line 1: the text ends too early")
}
try q.load("fn one() { 1 }")
let begun = Date()
for _ in 0..<1_000_000 { _ = try q.call("one") }
FileHandle.standardError.write("Swift: a call \(Int(Date().timeIntervalSince(begun) * 1000)) ns\n".data(using: .utf8)!)
print("ok")
