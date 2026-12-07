#!/bin/sh
# Fetches Bend 2 (bend2/bend.ts and bend2/base.bend of bendlang/bend) into
# vendor/bend2, at the commit named in vendor/bend2.rev, or at the commit or
# branch given as the first argument.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
rev=${1:-$(cat "$root/vendor/bend2.rev")}
mkdir -p "$root/vendor/bend2"
for f in bend.ts base.bend; do
  curl -fsSL "https://raw.githubusercontent.com/bendlang/bend/$rev/bend2/$f" -o "$root/vendor/bend2/$f.part"
  mv "$root/vendor/bend2/$f.part" "$root/vendor/bend2/$f"
done
echo "vendor/bend2: bendlang/bend at $rev"
