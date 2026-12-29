"""One-tail reduction for the 21-site union. Input from mixed_list."""
from collections import Counter
from pathlib import Path

T, U = [set(map(int,Path(f"s{i}").read_text().split())) for i in (10,11)]
assert len(T)==9579 and len(U)==504721
avoid = (1<<2) | (1<<23) | (1<<24)
one, two = Counter(), Counter()
for a in U:
    if a & avoid:
        continue
    tail = a >> 24
    if tail.bit_count()==1:
        assert a & ((1<<24)-1) in T
        one[tail]+=1
    if tail.bit_count()==2:
        two[tail]+=1
assert one == {1<<j:175 for j in range(1,8)}
assert two == {6:7130,12:10414}
# Every ten-site color omitting 83 which meets the tail costs at least 40.
for line in Path("edges10").read_text().splitlines():
    s,c,*_=map(int,line.split())
    if s>>24 and not s&4:
        assert c>=40
    if not s>>24:
        assert c>=34
print("Isolated complements without 83,104,105. Tail masks start at 105.")
print("One tail, core is a feasible ten-set",sum(one.values()),sorted(one.items()))
print("Two tails",sum(two.values()),sorted(two.items()))
print("PASS ordinary ten-set price checks")
