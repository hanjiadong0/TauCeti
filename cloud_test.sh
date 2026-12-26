#!/usr/bin/env bash
# One step of the test: prepare | mathlib | tauceti | build | lint | wrong | report
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); . "$here/draft.env"; lib=$here/lib
export PATH="$HOME/.elan/bin:$PATH"
modules() { for f in $FILES; do f=${f%.lean}; echo "${f//\//.}"; done; }
[ "$1" = prepare ] || cd "$lib"
case $1 in
prepare)
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  git clone -q --depth 1 --branch "$TAG" https://github.com/TauCetiProject/TauCeti "$lib"; cd "$lib"
  [ "$(git rev-parse HEAD)" = "$REV" ]
  for f in $FILES; do mkdir -p "$(dirname "$f")"; curl -sSfL "https://raw.githubusercontent.com/hanjiadong0/TauCeti/$HEAD/$f" -o "$f"; done
  git status --short; lean --version ;;
mathlib) mods=$(python3 "$here/needs.py" $FILES); echo "$mods" | wc -w; lake exe cache get $mods Mathlib.Tactic.Linter ;;
tauceti) lake cache get --mappings-only --package=TauCeti --rev="$REV" ;;
build) time lake build $(modules) ;;
lint)
  python3 - $(modules) < "$here/lint.py" > Lint.lean
  time lake env lean Lint.lean ;;
wrong)
  last=${FILES##* }; cp "$last" "$here/keep"; printf '\ntheorem cloud_probe : (1 : Nat) = 2 := rfl\n' >> "$last"
  if lake build "$(modules | tail -1)" > "$here/wrong.log" 2>&1; then echo "FAULT: the wrong draft passed"; exit 1; fi
  grep -m1 -A6 "error:.*Derived.lean\|cloud_probe" "$here/wrong.log"; mv "$here/keep" "$last" ;;
report) df -h / | tail -1; free -g | sed -n 2p; du -sh .lake "$HOME/.elan" "$HOME/.cache" 2>/dev/null || true ;;
esac
