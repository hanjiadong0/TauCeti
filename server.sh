#!/usr/bin/env bash
# One step of the test on the server: prepare | mathlib | tauceti | drafts. `draft.env` names the library, `drafts/N/` holds one draft each.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); . "$here/draft.env"; lib=$here/lib
raw=https://raw.githubusercontent.com/TauCetiProject/TauCeti
export PATH="$HOME/.elan/bin:$PATH"

test_one() {          # $1 = folder of the draft; the working folder is a clean overlay of the library. The last line names the result.
  local d=$1 f files; files=$(cd "$d/files" && find TauCeti -name '*.lean' | sort)
  while read -r f; do [ -z "$f" ] || rm -f "$f"; done < "$d/removed.txt"
  for f in $files; do
    mkdir -p "$(dirname "$f")"
    if [ "$BASE" = main ] && [ -f "$f" ] && curl -sSfL --retry 3 "$raw/$REV/$f" -o "$d/old" 2>/dev/null; then
      cp "$d/files/$f" "$d/new"
      git merge-file -q "$f" "$d/old" "$d/new" || { echo "CONFLICT with main in $f"; echo "@@ RESULT apply"; return; }
    else cp "$d/files/$f" "$f"; fi
  done
  timeout 60m lake build $(sed 's/\.lean$//; s#/#.#g' <<< "$files") 2>&1 | grep -v "Fetched\|Replayed\|^trace: " || { echo "@@ RESULT build"; return; }
  timeout 20m lake env lean "$d/Lint.lean" 2>&1 || { echo "@@ RESULT lint"; return; }
  echo "@@ RESULT pass"
}

[ "$1" = prepare ] || cd "$lib"
case $1 in
prepare)
  at=$REV
  [ "$BASE" = tag ] || at=$(git ls-remote https://github.com/TauCetiProject/TauCeti refs/heads/main | cut -f1)
  version=$(curl -sSfL --retry 3 "$raw/$REV/lean-toolchain")
  [ "$version" = "$(curl -sSfL --retry 3 "$raw/$at/lean-toolchain")" ] || { echo "main has another Lean version"; exit 1; }
  (curl -sSfL --retry 3 https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain "$version" > "$here/elan.log" 2>&1) & elan=$!
  mkdir "$lib"; curl -sSfL --retry 3 "https://codeload.github.com/TauCetiProject/TauCeti/tar.gz/$at" | tar xz -C "$lib" --strip-components=1
  wait $elan || { cat "$here/elan.log"; exit 1; }; echo "BASE $BASE $at"; lean --version ;;
mathlib) lake exe cache get $(python3 "$here/needs.py" "$here"/drafts/*/files) Mathlib.Tactic.Linter ;;
tauceti) lake cache get --mappings-only --package=TauCeti --rev="$REV" ;;
drafts)
  for d in "$here"/drafts/*/; do
    d=${d%/}; n=$(basename "$d"); t=$HOME/test/$n; mkdir -p "$t/up" "$t/work" "$t/lib"
    sudo mount -t overlay overlay -o "lowerdir=$lib,upperdir=$t/up,workdir=$t/work" "$t/lib"
    echo "@@ DRAFT $n"
    (cd "$t/lib"; test_one "$d") || echo "@@ RESULT fault"
    sudo umount "$t/lib" || true
  done ;;
esac
