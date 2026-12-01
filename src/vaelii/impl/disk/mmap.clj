;; SPDX-License-Identifier: SSPL-1.0
;; Copyright © 2026 Vaelii LLC and the Vaelii contributors.
(ns vaelii.impl.disk.mmap
  "Maps index-image sections through `java.lang.foreign.Arena` (JDK 22+), so
  `snapshot-close!` unmaps them when the index state is dropped.  The sections are
  little-endian `int` and `long` columns, read through the `ByteBuffer` `asByteBuffer`
  returns.  The `Arena` is shared: the trie and the roots map two sections of one image,
  and both install one close-once release of it (`index-snapshot/release-once`).  See
  docs/storage.md."
  (:import [java.lang.foreign Arena MemorySegment]
           [java.nio ByteBuffer ByteOrder IntBuffer LongBuffer]
           [java.nio.channels FileChannel FileChannel$MapMode]))

(defn shared-arena
  "An `Arena` whose segments stay alive until `close`, from any thread."
  ^Arena []
  (Arena/ofShared))

(defn map-ints
  "Map `n` little-endian ints at byte `off` of `ch` under `arena`, as an `IntBuffer`."
  ^IntBuffer [^FileChannel ch ^long off ^long n ^Arena arena]
  (let [^MemorySegment seg (.map ch FileChannel$MapMode/READ_ONLY off (* 4 n) arena)
        ^ByteBuffer bb (.asByteBuffer seg)]
    (-> (.order bb ByteOrder/LITTLE_ENDIAN)
        (.asIntBuffer))))

(defn map-longs
  "Map `n` little-endian longs at byte `off` of `ch` under `arena`, as a `LongBuffer`."
  ^LongBuffer [^FileChannel ch ^long off ^long n ^Arena arena]
  (let [^MemorySegment seg (.map ch FileChannel$MapMode/READ_ONLY off (* 8 n) arena)
        ^ByteBuffer bb (.asByteBuffer seg)]
    (-> (.order bb ByteOrder/LITTLE_ENDIAN)
        (.asLongBuffer))))
