#!/usr/bin/env bash
# Run inside the fresh temporary directory printed by reproduce61.sh, after its PASS.
# The input files raw and edges10 are produced there. Requires GNU C++17 and python-sat.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
test -e raw && test -e edges10 || { echo "Start from the reproduction directory" >&2; exit 1; }
run=$(mktemp -d)
echo "Working directory $run"
ln -s "$PWD/raw" "$run/raw"
ln -s "$PWD/edges10" "$run/edges10"
cd "$run"
for c in mixed_raw transfer_batch transfer_price transfer_prereq; do
    g++ -O3 -std=c++17 -march=native "$src/$c.cpp" -o "$c"
done
for n in 111; do
    sed -e "s/N = 112/N = $n/" -e 's/i < 9 || i >= 80/i >= N - 32/' \
        -e 's/{0, i + 1, j + 1}/{0, i + 113-N, j + 113-N}/' \
        -e 's/cout << gate.size() << " " << root/cout << root/' \
        -e '/int main() {/a\  ios::sync_with_stdio(false);' "$src/shapes.cpp" > compressed.cpp
    g++ -O3 -std=c++17 -march=native compressed.cpp -o compressed
    ./compressed | ./mixed_raw >"raw$n"
done
./transfer_prereq >mins
cat mins
grep -Fx 'min on 111 8' mins
grep -Fx 'ten pair min 61' mins
./transfer_price >prresult
./transfer_batch <prresult
sha256sum -c "$src/transfer.sha256"
python3 -B "$src/transfer_sat.py"
