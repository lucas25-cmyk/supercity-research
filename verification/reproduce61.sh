#!/usr/bin/env bash
# GNU C++17, Bash, coreutils, little-endian 64-bit Linux.
# Run beside the source files. All write operations use a new working directory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
run=$(mktemp -d)
echo "Working directory $run"
cd "$run"
for file in shapes diagram14 mixed_{raw,cost,list,facts,balance,scan,join,verify} right_{edges,pairs,isolate,third,subsets,price,twenty}; do
 g++ -std=c++17 -O3 -march=native "$src/$file.cpp" -o "$file"
done
./shapes > source
read -r count root < source
test "$count" -eq "$((root+1))"
{ echo "$root"; tail -n +2 source; } > circuit
./mixed_raw < circuit >raw
./diagram14 rt 14 < circuit >z14 2>diagram.log
./mixed_cost 10 10 9999 outside <circuit >A10 2>outside.log
./mixed_cost 8 70 9999 core <circuit >cf8 2>core.log
./mixed_cost 13 45 9999 size <circuit >che13 2>size13.log
./mixed_cost 14 45 9999 size <circuit >che14 2>size14.log
sha256sum -c "$src/diagrams.sha256"
./mixed_facts
./mixed_balance >invalid
test ! -s invalid
./mixed_list
cmp s10 "$src/ten-masks.txt"
python3 -IB "$src/layouts29.py" s10 >layout-log
cmp layout-log "$src/layouts29.txt"
./mixed_scan 10 4 2 4 stdin 45 <s10 >p10 2>log10
./mixed_scan 11 5 2 5 stdin 55 <s11 >p11 2>log11
./mixed_scan 12 5 2 5 stdin 48 <s12 >p12 2>log12
test "$(wc -l <p10)" -eq 10502
test "$(wc -l <p11)" -eq 4003508
test "$(wc -l <p12)" -eq 7257927
evaluate() {
 local name="j$1$2"
 ./mixed_join "$1" "$2" >"$name"
 test "$(wc -c <"$name")" -eq "$((16*$3))"
 ./mixed_verify "$name" >invalid
 test ! -s invalid
}
evaluate 10 11 670073
evaluate 10 12 1906329
evaluate 11 10 188905
evaluate 11 11 1374818
./right_edges 10 0 0 0 >edges10
test "$(wc -l <edges10)" -eq 9579
./right_pairs >pair10
./right_isolate <pair10 >triples
test "$(wc -l <triples)" -eq 19090
./right_third <triples >eligible
test "$(wc -l <eligible)" -eq 359
./right_subsets <eligible >masks
test "$(wc -l <masks)" -eq 447
./right_price <masks >invalid
test ! -s invalid
./right_twenty >invalid
test ! -s invalid
echo 'PASS mixed tables and two ten-site supports and the final twenty-site equality case'

