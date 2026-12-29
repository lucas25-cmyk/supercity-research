"""Index the remaining complements. Execute in the directory with s10 and s11."""
from collections import Counter
from pathlib import Path
import hashlib

T, U = [set(map(int,Path(f"s{i}").read_text().split())) for i in (10,11)]
assert len(T)==9579 and len(U)==504721
counts=Counter()
patterns=Counter()
digest=hashlib.sha256()
with open("remaining-masks.tsv","wb") as out:
    out.write(b"triangle_size\twindow_sites\tcomplement_mask\n")
    for u, masks in ((21,U),(22,T)):
        for a in sorted(masks):
            if a&4:
                continue
            c=24-(a&0xffffff).bit_count()
            if c not in (14,15):
                continue
            # At 21, a removable vertex can be given to a triangle partner
            # as a private endpoint, increasing the union size by one.
            reducible=(u==21 and any((a ^ (1<<v)) in T for v in range(32) if a>>v&1))
            counts[u,c,reducible]+=1
            if reducible:
                continue
            if (u,c)==(21,14):
                assert a & (1<<23)
            if (u,c)==(21,15) and not a&(1<<24):
                assert a>>24 in (6,12) and not a&(1<<23)
            patterns[u,c,a>>24]+=1
            data=f"{u}\t{c}\t{a}\n".encode("ascii")
            out.write(data)
            digest.update(data)
print("Union size, window sites, retained complements, released to size 22")
for u in (21,22):
    for c in (14,15):
        print(u,c,counts[u,c,False],counts[u,c,True])
assert patterns=={(21,14,1):13956,(21,15,3):108962,(21,15,6):7130,(21,15,12):10414,(22,14,0):348,(22,15,1):114}
print("Total retained",sum(n for (u,c,r),n in counts.items() if not r))
print("SHA256 data rows excluding header",digest.hexdigest())
