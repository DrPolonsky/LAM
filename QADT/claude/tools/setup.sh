#!/bin/sh
# Fetch the pinned agda-stdlib into vendor/ (git-ignored).  Idempotent.
# Nothing outside this folder is read or written, ~/.agda included.
set -e
ROOT=$(cd "$(dirname "$0")/.." && pwd)
VER=2.3
SHA256=407286af16f2b5b8aebe577b3610ae9b40ce296ed3c03c66444b5801c2fa3012
DIR="$ROOT/vendor/agda-stdlib-$VER"
TGZ="$ROOT/vendor/download/agda-stdlib-v$VER.tar.gz"
if [ -f "$DIR/standard-library.agda-lib" ]; then echo "stdlib $VER present: $DIR"; exit 0; fi
mkdir -p "$ROOT/vendor/download"
[ -f "$TGZ" ] || curl -sSL -o "$TGZ" "https://github.com/agda/agda-stdlib/archive/refs/tags/v$VER.tar.gz"
echo "$SHA256  $TGZ" | shasum -a 256 -c -
tar xzf "$TGZ" -C "$ROOT/vendor"
echo "stdlib $VER installed: $DIR"
