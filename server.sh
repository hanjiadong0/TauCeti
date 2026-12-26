#!/usr/bin/env bash
# One step of the test on the server: prepare | mathlib | tauceti | build | lint. `draft.env` names the library, `draft/` holds the files.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); . "$here/draft.env"; lib=$here/lib
export PATH="$HOME/.elan/bin:$PATH"
files() { (cd "$here/draft" && find TauCeti -name '*.lean' | sort); }
modules() { files | sed 's/\.lean$//; s#/#.#g'; }
[ "$1" = prepare ] || cd "$lib"
case $1 in
prepare)
  raw=https://raw.githubusercontent.com/TauCetiProject/TauCeti; at=$REV
  [ "$BASE" = tag ] || at=$(git ls-remote https://github.com/TauCetiProject/TauCeti refs/heads/main | cut -f1)
  version=$(curl -sSfL --retry 3 "$raw/$REV/lean-toolchain")
  [ "$version" = "$(curl -sSfL --retry 3 "$raw/$at/lean-toolchain")" ] || { echo "main has another Lean version"; exit 1; }
  (curl -sSfL --retry 3 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain "$version" > "$here/elan.log" 2>&1) & elan=$!
  mkdir "$lib"; curl -sSfL --retry 3 "https://codeload.github.com/TauCetiProject/TauCeti/tar.gz/$at" | tar xz -C "$lib" --strip-components=1
  echo "BASE $BASE $at"; cd "$lib"
  while read -r f; do [ -z "$f" ] || rm -f "$f"; done < "$here/removed.txt"
  files | while read -r f; do
    mkdir -p "$(dirname "$f")"
    if [ "$BASE" = main ] && [ -f "$f" ] && curl -sSfL --retry 3 "$raw/$REV/$f" -o "$here/old" 2>/dev/null; then
      cp "$here/draft/$f" "$here/new"; git merge-file -q "$f" "$here/old" "$here/new" || { echo "CONFLICT with main in $f"; exit 1; }
    else cp "$here/draft/$f" "$f"; fi
  done
  wait $elan || { cat "$here/elan.log"; exit 1; }; lean --version ;;
mathlib) lake exe cache get $(python3 "$here/needs.py" $(files)) Mathlib.Tactic.Linter ;;
tauceti) lake cache get --mappings-only --package=TauCeti --rev="$REV" ;;
build) lake build $(modules) 2>&1 | grep -v "Fetched\|Replayed" ;;
lint) lake env lean "$here/Lint.lean" ;;
esac
