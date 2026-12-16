#!/bin/sh
# Run from the project root after building Patterns, via 'make crosscheck'.
set -eu
file=.lake/project.ndjson
echo "Exporting Patterns to $file"
leanexport Patterns > "$file"

for checker in leanchecker leanchecker-paranoid lean4lean con-leche con-ron nanoda_bin
do
  echo "Replaying with $checker"
  case "$checker" in
    leanchecker*) "$checker" --from-export "$file" ;;
    lean4lean) "$checker" --import "$file" ;;
    nanoda_bin)
      # Nanoda overflowed its default stack on a previous export.
      # The config uses one thread. Set both main and worker stack limits.
      (
        ulimit -s 262144
        RUST_MIN_STACK=268435456 "$checker" scripts/nanoda.json
      )
      ;;
    *) "$checker" "$file" ;;
  esac
done
echo "All six export checks succeeded."
