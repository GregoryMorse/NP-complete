"""Build the pinned Kissat and AE binaries with binary-safe proof files.

The archived blind25 protocol pins the hash of its entire builder. Reuse
its downloads, compiler flags and object cache without changing that file.
"""
import os

from np.benchmarks.blind25 import build


def main():
    if os.name != "nt":
        return build.main()

    unpack = build.unpack

    def binary_unpack(name, fetch):
        root, files = unpack(name, fetch)
        file = root / "file.c"
        data = file.read_bytes()
        # Text output expands byte 0x0a inside binary DRAT literals.
        old = b'file->file = fopen (path, "w");'
        if data.count(old) != 1:
            raise ValueError("unexpected proof output interface")
        file.write_bytes(data.replace(old, b'file->file = fopen (path, "wb");'))
        return root, files

    build.unpack = binary_unpack
    try:
        build.main()
    finally:
        build.unpack = unpack


if __name__ == "__main__":
    main()
