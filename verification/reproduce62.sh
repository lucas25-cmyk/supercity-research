#!/usr/bin/env bash
# 64-bit little-endian x86 GNU C++17 with BMI2 and vector extensions.
# This is the supplement to reproduce61.sh. Use an empty temporary directory.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
run=$(mktemp -d)
echo "Working directory $run"
cd "$run"
for file in shapes mixed_raw diagram14 mixed_list right_edges window_{eleven,avoid,diagram,tail,facts,profiles,split,isolate,join,verify,last,direct,absent,two,tight,narrow,tencase,screenten,ten21,screen21,banks,crosscheck}; do
 g++ -std=c++17 -O3 -march=native "$src/$file.cpp" -o "$file"
done
./shapes > source
read -r count root < source
test "$count" -eq "$((root+1))"
{ echo "$root"; tail -n +2 source; } > circuit
./mixed_raw < circuit >raw
./diagram14 rt 14 < circuit >z14 2>diagram.log
./mixed_list
cmp s10 "$src/ten-masks.txt"
python3 -IB "$src/window_remaining.py" >remaining62.txt
cmp remaining62.txt "$src/remaining62.txt"
cmp remaining-masks.tsv "$src/remaining-masks.tsv"
./right_edges 10 0 0 0 >edges10 2>ten.log
./window_eleven 11 0 0 0 >edges11 2>eleven.log
./window_avoid 10 0 0 0 >avoid 2>avoid.log
test "$(wc -l <avoid)" -eq 9579
test "$(awk '$2==36{n++}END{print n+0}' avoid)" -eq 8
./window_diagram 32 46 104 0 0 >g46 2>g.log
./window_diagram 14 62 104 1 112 >w24 2>w.log
./window_diagram 8 52 104 0 104 >J8 2>j.log
sha256sum -c "$src/windows.sha256"
for g in g46 w24;do
 ./window_tail "$g" >"R$g"
 ./window_tail "$g" 1 >"Q$g"
done
./window_facts
for c in 14 15 16 17 18 19;do
 ./window_profiles 20 "$c" >"U$c" 2>"profiles$c.log"
done
./window_profiles 21 14 >V14
test ! -s V14
./window_split >e14 2>split.log
./window_isolate >eqout 2>isolate.log
test "$(wc -l <eqout)" -eq 133390
: >residual
for c in 14 15 16 17 18 19;do
 if [ "$c" != 14 ];then
  ./window_join "$c" <eqout >"e$c" 2>"join$c.log"
 fi
 ./window_verify 41 <"e$c" >"res$c" 2>"verify$c.log"
 echo "Window $c"
 wc -l "e$c" "res$c"
 cat "res$c" >>residual
done
./window_last <residual >unresolved
test ! -s unresolved
./window_direct <residual >raw-costs
python3 -IB "$src/layouts30.py" s10 >layout-log
cmp layout-log "$src/layouts30.txt"

./window_profiles 21 15 >V15
./window_absent 15 >absent21
test ! -s absent21
./window_profiles 22 14 >T14
./window_two 14 >early22 2>early22.log
./window_verify 52 <early22 >after22
test ! -s after22
for g in g46 w24;do ./window_tail "$g" 1 1 >"B$g"; done
./window_profiles 22 15 >T15
python3 -IB - <<'PYEND'
r=[int(l.split()[0]) for l in open('edges10')]
assert r==list(map(int,open('s10')))
t=[q for q in r if q&4 and q>>24]
assert len(t)==8960 and t[8910:]==[q for q in t if q & (15<<19) == (15<<19)]
PYEND
previous=0
total=0
for ceiling in 3250 6100 7300 7700 8000 8300 8500 8540 8600 8650 8700 8750 8910 8915 8920; do
 ./window_two 15 "$ceiling" "$previous" >omit22 2>"omit22-$ceiling.log"
 count=$(wc -l <omit22)
 echo "Up to $ceiling, this segment $count"
 total=$((total+count))
 ./window_tight <omit22 >after15
 test ! -s after15
 previous=$ceiling
done
for ceiling in $(seq 8921 8960);do
 ./window_two 15 "$ceiling" "$previous" >omit22 2>"omit22-$ceiling.log"
 count=$(wc -l <omit22)
 total=$((total+count))
 ./window_narrow <omit22 >after15
 test ! -s after15
 previous=$ceiling
done
echo "Total $total"
./window_tencase >tenpass
./window_screenten <tenpass >after10
test ! -s after10
python3 -IB "$src/window_release.py" >release62.txt
cmp release62.txt "$src/release62.txt"
./window_ten21 >tenpass21
./window_screen21 <tenpass21 >afterten21
test ! -s afterten21
./window_banks >bankcounts
./window_crosscheck >second-census
cmp second-census "$src/second-census.txt"
cmp bankcounts "$src/census62.txt"
python3 -IB "$src/test31.py" >run31
cmp run31 "$src/test31.txt"
echo 'PASS window tables, twenty-site exclusion, omission tests, census and 31-site example'
