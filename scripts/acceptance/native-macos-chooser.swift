import AppKit
import ApplicationServices
import CoreGraphics
import Foundation

struct Failure: Error { let message: String }
let args = CommandLine.arguments
let appPath = URL(fileURLWithPath: args[1])
let fixture = URL(fileURLWithPath: args[2]).standardizedFileURL
let evidence = URL(fileURLWithPath: args[3])
try FileManager.default.createDirectory(at: evidence, withIntermediateDirectories: true)
guard AXIsProcessTrusted() else { throw Failure(message: "Screen test process lacks AX permission") }

func attribute(_ node: AXUIElement, _ name: String) -> AnyObject? {
    var value: CFTypeRef?
    guard AXUIElementCopyAttributeValue(node, name as CFString, &value) == .success else { return nil }
    return value
}

func elements(_ node: AXUIElement, _ name: String) -> [AXUIElement] {
    attribute(node, name) as? [AXUIElement] ?? []
}

func childMatching(_ node: AXUIElement, depth: Int = 0, _ match: (AXUIElement) -> Bool) -> AXUIElement? {
    if match(node) { return node }
    if depth >= 14 { return nil }
    for child in elements(node, kAXChildrenAttribute) + elements(node, "AXSheets") {
        if let found = childMatching(child, depth: depth + 1, match) { return found }
    }
    return nil
}

func label(_ node: AXUIElement) -> [String] {
    [kAXTitleAttribute, kAXDescriptionAttribute, kAXValueAttribute, kAXHelpAttribute, kAXPlaceholderValueAttribute]
        .compactMap { attribute(node, $0) as? String }
}

func waitFor<T>(_ description: String, _ match: () -> T?) throws -> T {
    let end = Date().addingTimeInterval(18)
    repeat {
        if let value = match() { return value }
        RunLoop.current.run(until: Date().addingTimeInterval(0.15))
    } while Date() < end
    throw Failure(message: description)
}

func dumpTree(_ node: AXUIElement, depth: Int = 0) {
    if depth > 8 { return }
    let role = attribute(node, kAXRoleAttribute) as? String ?? ""
    let title = (attribute(node, kAXTitleAttribute) as? String) ?? (attribute(node, kAXDescriptionAttribute) as? String) ?? ""
    FileHandle.standardError.write(Data((String(repeating: " ", count: depth) + role + " " + title + "\n").utf8))
    for child in elements(node, kAXChildrenAttribute) + elements(node, "AXSheets") {
        dumpTree(child, depth: depth + 1)
    }
}

let root = URL(fileURLWithPath: "/private/tmp/dp-picker-\(UUID().uuidString.prefix(8))")
try FileManager.default.createDirectory(at: root, withIntermediateDirectories: true, attributes: [.posixPermissions: 0o700])
defer { try? FileManager.default.removeItem(at: root) }
let process = Process()
process.executableURL = appPath.appendingPathComponent("Contents/MacOS/droppass-vault")
process.environment = ProcessInfo.processInfo.environment.merging(["DROPPASS_DATA_DIR": root.path]) { _, fixture in fixture }
let appLog = evidence.appendingPathComponent("app.log")
_ = FileManager.default.createFile(atPath: appLog.path, contents: nil)
let logHandle = try FileHandle(forWritingTo: appLog)
process.standardOutput = logHandle
process.standardError = logHandle
try process.run()
defer {
    if process.processIdentifier > 0 && process.isRunning {
        process.terminate()
        process.waitUntilExit()
    }
}
let app = try waitFor("Package did not register as a native app") {
    NSRunningApplication(processIdentifier: process.processIdentifier)
}
let target = AXUIElementCreateApplication(app.processIdentifier)
AXUIElementSetMessagingTimeout(target, 2)
func find(_ title: String, role: String? = nil) -> AXUIElement? {
    elements(target, kAXWindowsAttribute).lazy.compactMap { window in
        childMatching(window) { node in
            if let role, attribute(node, kAXRoleAttribute) as? String != role { return false }
            return label(node).contains(title)
        }
    }.first
}
func press(_ title: String) throws {
    let button = try waitFor("Missing button \(title)") { find(title, role: kAXButtonRole) }
    guard AXUIElementPerformAction(button, kAXPressAction as CFString) == .success else {
        throw Failure(message: "Could not activate \(title)")
    }
}
func key(_ code: CGKeyCode, flags: CGEventFlags = []) {
    for down in [true, false] {
        let event = CGEvent(keyboardEventSource: nil, virtualKey: code, keyDown: down)
        event?.flags = flags
        event?.postToPid(app.processIdentifier)
    }
}
func type(_ value: String) {
    for unit in value.utf16 {
        var utf16 = unit
        for down in [true, false] {
            let event = CGEvent(keyboardEventSource: nil, virtualKey: 0, keyDown: down)
            event?.keyboardSetUnicodeString(stringLength: 1, unicodeString: &utf16)
            event?.postToPid(app.processIdentifier)
        }
    }
}
func chooser() -> AXUIElement? {
    elements(target, kAXWindowsAttribute).lazy.compactMap { window in
        if (attribute(window, kAXSubroleAttribute) as? String) == "AXDialog" { return window }
        return childMatching(window) { node in
            (attribute(node, kAXRoleAttribute) as? String) == kAXSheetRole
        }
    }.first
}
func screen(_ name: String) {
    let info = CGWindowListCopyWindowInfo(.optionOnScreenOnly, kCGNullWindowID) as? [[String: Any]] ?? []
    guard let window = info.first(where: { $0[kCGWindowOwnerPID as String] as? pid_t == app.processIdentifier }),
          let number = window[kCGWindowNumber as String] else { return }
    let capture = Process()
    capture.executableURL = URL(fileURLWithPath: "/usr/sbin/screencapture")
    capture.arguments = ["-x", "-l", String(describing: number), evidence.appendingPathComponent(name + ".png").path]
    try? capture.run()
    if capture.isRunning { capture.waitUntilExit() }
}
do {
    _ = app.activate()
    let password = try waitFor("Missing Master password") { find("Master password") }
    _ = AXUIElementSetAttributeValue(password, kAXFocusedAttribute as CFString, kCFBooleanTrue)
    type("fixture native chooser")
    try press("Create Vault")
    try press("New Item")
    try press("Import 1PUX")
    try press("Choose 1PUX file")
    _ = try waitFor("NSOpenPanel did not open") { chooser() }
    screen("open")
    key(53)
    _ = try waitFor("NSOpenPanel did not close after Escape") { chooser() == nil ? true : nil }
    _ = try waitFor("Import form did not return after cancel") { find("Choose 1PUX file") }
    screen("cancelled")
    try press("Choose 1PUX file")
    _ = try waitFor("NSOpenPanel did not reopen") { chooser() }
    key(5, flags: [.maskCommand, .maskShift])
    RunLoop.current.run(until: Date().addingTimeInterval(0.35))
    type(fixture.path)
    key(36)
    RunLoop.current.run(until: Date().addingTimeInterval(0.4))
    if chooser() != nil { key(36) }
    _ = try waitFor("Chosen archive did not reach the import preview") { find(fixture.lastPathComponent) }
    screen("preview")
    print("F090: packaged macOS opened and cancelled NSOpenPanel, then previewed the valid archive")
} catch {
    FileHandle.standardError.write(Data(("Failed: \(error); process running=\(process.isRunning)\n").utf8))
    for window in elements(target, kAXWindowsAttribute) { dumpTree(window) }
    screen("failure")
    if let log = try? Data(contentsOf: appLog) { FileHandle.standardError.write(log) }
    throw error
}
