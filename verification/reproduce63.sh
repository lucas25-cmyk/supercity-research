#!/usr/bin/env bash
# The optional row-by-row screens are independent of ExactFour.
# x86-64 with BMI2, little endian, GNU C++20. Use an empty temporary work tree.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
run=$(mktemp -d)
echo "Working directory $run"
cd "$run"
unset ITEMS
g++ -std=c++20 -O3 "$src/quick.cpp" -o quick
python3 -IB "$src/cross4.py" ./quick >positive
if [[ "${1:-}" == '--saved' ]]; then
  cp "$src"/search/{pri,a249,a243,a252} .
  cp "$src/remaining-masks.tsv" .
else
  for file in shapes mixed_raw diagram14 mixed_list window_diagram; do
    g++ -std=c++20 -O3 -march=native "$src/$file.cpp" -o "$file"
  done
  for file in quad scan trim original pref any target group;do
    g++ -std=c++20 -O3 -march=native -I"$src" "$src/search/$file.cpp" -o "$file"
  done
  ./shapes >source
  read -r count root <source
  test "$count" -eq "$((root+1))"
  { echo "$root"; tail -n +2 source; } >circuit
  ./mixed_raw <circuit >raw
  head -n 1 "$src/windows.sha256" |sha256sum -c -
  ./diagram14 rt 14 <circuit >z14 2>diagram.log
  ./mixed_list
  python3 -IB "$src/window_remaining.py" >remaining62.txt
  cmp remaining-masks.tsv "$src/remaining-masks.tsv"
  ./window_diagram 32 54 104 0 0 >g54 2>binary.log
  ./quad 9 35 104 0 104 0 >q90 2>first.log
  ./quad 9 46 104 0 104 0 >q9-0-46 2>second.log
  ./quad 9 36 104 0 104 1 >q9-1-36 2>third.log
  ./quad 10 38 104 0 104 0 >q10-0-38 2>fourth.log
  sha256sum -c "$src/roles.sha256"
  ./scan 21 14 20000 q90 35 q9-1-36 36 >out14
  test "$(wc -l <out14)" -eq 84603
  ./trim 50 4269801471 <out14 >t14
  test ! -s t14
  ./original <out14
  ./pref 249 243 252 >pri
  for t in 249 243 252;do ./any "$t" <pri >"a$t";done
  ITEMS=a249 ./target 21 249 99999 >q249
  test "$(wc -l <q249)" -eq 187527
  sha256sum -c "$src/search/triples.sha256"
  ./group 51 4194303999 999999 500000 021 <q249 >result249
  ./trim 51 4194303999 <q249 >tr249
  test ! -s result249 && test ! -s tr249 || exit 1
fi
sha256sum -c "$src/search/stages.sha256"
python3 -IB "$src/masks63.py" >census63.txt
cmp census63.txt "$src/census63.txt"
cmp disposition63.tsv "$src/disposition63.tsv"
cat census63.txt
