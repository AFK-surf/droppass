const DATABASE = "droppass";
const VERSION = 1;
const RECORDS = "encrypted-records";

export function openEncryptedStore() {
  return new Promise((resolve, reject) => {
    const request = indexedDB.open(DATABASE, VERSION);
    request.onupgradeneeded = () => request.result.createObjectStore(RECORDS);
    request.onerror = () => reject(request.error);
    request.onsuccess = () => {
      const database = request.result;
      database.onversionchange = () => database.close();
      resolve(database);
    };
  });
}

// Keys are opaque vault IDs, record classes and record IDs. Values at this
// boundary are serialized envelopes or the public, authenticated bootstrap.
export function readEncryptedRecord(database, key) {
  return new Promise((resolve, reject) => {
    const transaction = database.transaction(RECORDS, "readonly");
    const request = transaction.objectStore(RECORDS).get(key);
    transaction.oncomplete = () => resolve(request.result ?? null);
    transaction.onabort = () => reject(transaction.error);
  });
}

// Apply the journal and record mutations together. A caller can acknowledge a
// mutation only after IndexedDB commits the entire transaction.
export async function commitEncryptedRecords(database, changes) {
  for (const { value } of changes) {
    if (value !== null && !(value instanceof Uint8Array)) {
      throw new TypeError("Encrypted records must use the binary wire format");
    }
  }
  await new Promise((resolve, reject) => {
    const transaction = database.transaction(RECORDS, "readwrite");
    const records = transaction.objectStore(RECORDS);
    transaction.oncomplete = () => resolve();
    transaction.onabort = () => reject(transaction.error ?? new Error("Storage changed during sync"));
    try {
      for (const { key, value, expected, strict } of changes) {
        if (expected) {
          const read = records.get(key);
          read.onsuccess = () => {
            const current = read.result;
            if (current?.length === expected.length && expected.every((byte, i) => current[i] === byte)) records.delete(key);
            else if (strict) transaction.abort();
          };
        } else if (value === null) records.delete(key);
        else records.put(value, key);
      }
    } catch (error) {
      transaction.abort();
      reject(error);
    }
  });
}

export function listEncryptedKeys(database, prefix) {
  return new Promise((resolve, reject) => {
    const transaction = database.transaction(RECORDS, "readonly");
    const range = IDBKeyRange.bound(prefix, [...prefix, []], true, true);
    const request = transaction.objectStore(RECORDS).getAllKeys(range);
    transaction.oncomplete = () => resolve(request.result);
    transaction.onabort = () => reject(transaction.error);
  });
}

export function listEncryptedRecords(database, prefix) {
  return new Promise((resolve, reject) => {
    const transaction = database.transaction(RECORDS, "readonly");
    const records = transaction.objectStore(RECORDS);
    const range = IDBKeyRange.bound(prefix, [...prefix, []], true, true);
    const keys = records.getAllKeys(range);
    const values = records.getAll(range);
    transaction.oncomplete = () => resolve(keys.result.map((key, index) => [key, values.result[index]]));
    transaction.onabort = () => reject(transaction.error);
  });
}

export function claimEncryptedRecord(database, key, value) {
  return new Promise((resolve, reject) => {
    const transaction = database.transaction(RECORDS, "readwrite");
    const request = transaction.objectStore(RECORDS).add(value, key);
    let duplicate = false;
    request.onerror = (event) => {
      if (request.error?.name === "ConstraintError") {
        duplicate = true;
        event.preventDefault();
        event.stopPropagation();
      }
    };
    transaction.oncomplete = () => resolve(!duplicate);
    transaction.onabort = () => reject(transaction.error);
  });
}
