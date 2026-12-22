"""Pack one release tree without the host's timestamps, owner or umask."""

import gzip
import os
from pathlib import Path
import shutil
import stat
import sys
import tarfile
import zipfile


def permissions(directory, symlink, mode):
    if symlink:
        return 0o777
    return 0o755 if directory or mode & 0o111 else 0o644


def normalize(member):
    member.uid = member.gid = member.mtime = 0
    member.uname = member.gname = ""
    member.mode = permissions(member.isdir(), member.issym(), member.mode)
    return member


def write_zip(archive, path, name):
    mode = path.lstat().st_mode
    directory = stat.S_ISDIR(mode)
    # ZipInfo defaults to the first representable DOS timestamp (1980-01-01).
    entry = zipfile.ZipInfo(name + "/" if directory else name)
    entry.create_system = 3
    perms = permissions(directory, stat.S_ISLNK(mode), mode)
    entry.external_attr = (stat.S_IFMT(mode) | perms) << 16
    if directory:
        entry.external_attr |= 0x10
        archive.writestr(entry, b"")
        for child in sorted(path.iterdir(), key=lambda p: p.name):
            write_zip(archive, child, name + "/" + child.name)
    elif stat.S_ISLNK(mode):
        archive.writestr(entry, os.fsencode(os.readlink(path)))
    else:
        entry.compress_type = zipfile.ZIP_DEFLATED
        with path.open("rb") as source, archive.open(entry, "w") as output:
            shutil.copyfileobj(source, output)


if __name__ == "__main__":
    source, destination = map(Path, sys.argv[1:])
    if destination.suffix == ".zip":
        with zipfile.ZipFile(destination, "w") as archive:
            write_zip(archive, source, source.name)
    else:
        with destination.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as stream:
            with tarfile.open(mode="w|", fileobj=stream) as archive:
                # tarfile.add walks directories in sorted order. A source of "." keeps the site at the root.
                archive.add(source, arcname=source.name or ".", filter=normalize)
