import ApplicationServices
import CoreGraphics
let session = CGSessionCopyCurrentDictionary() as? [String: Any]
print("GUI", session != nil, "Locked", session?["CGSSessionScreenIsLocked"] as? Bool ?? false, "AX", AXIsProcessTrusted())
