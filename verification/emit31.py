"""Emit complete reply trees. All leaf checks are performed by Lean."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bank31 import group_tree
print("""import Five
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Reply
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
def skipA (i : ℕ) := decide ((85 ≤ i ∧ i < 88) ∨ i=91 ∨ (98 ≤ i ∧ i < 104))
def skipB (i : ℕ) := decide ((80 ≤ i ∧ i < 85 ∧ i≠82) ∨ (88 ≤ i ∧ i < 91) ∨ i=92 ∨ (94 ≤ i ∧ i < 97))""")
for key,n,fn,t in [
                     ('omitA',112,'skipA',group_tree(0)),('omitB',112,'skipB',group_tree(1))]:
    num=0
    def emit(tree,depth):
        global num
        if tree[0]=='answer':
            i,j=tree[1] or (n+1,0)
            return f'(stop {i-1} {n-j})'
        way,k,l,r=tree
        dim='x' if way=='prefix' else 'y'
        if dim=='y':k=n+1-k
        chunk=f'({dim} {k} {emit(l,depth+1)} {emit(r,depth+1)})'
        if depth%4==0:
            num+=1
            name=f'{key}Part{num}'
            print('private def',name,': Reply :=',chunk)
            return name
        return chunk
    root=emit(t,0)
    print(f'theorem {key}Tree : Axis 13 (checkedRegion (keep {n} {fn}) 0 {n+1} 0 {n+1}) := by')
    print(f'  apply replySound (s:={root})\n  decide +kernel\n#print axioms {key}Tree')
print("end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice")
