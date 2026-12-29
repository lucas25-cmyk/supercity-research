"""Emit the obstruction lists and five full tree proofs for the smaller installation."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bank25 import gettree,installed,holes,singles
print("""import AuditLeaves
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Reply Finset
set_option maxHeartbeats 45000000
set_option maxRecDepth 16384""")
print("def bank25 : Finset ℕ := (", [v-1 for v in sorted(installed)]," : List ℕ).toFinset")
print("def cases25 : ℕ → List (ℕ × ℕ)")
for w in range(5):
    print("  |",w,"=>",[(a-1,b-1) for a,b in sorted(holes[w]|{(i,i) for i in singles[w]})])
print("""  | _ => []
def retain25 (w x y : ℕ) : Bool :=
  (x == 112 && y == 112) || (decide (x+y<112) &&
    (cases25 w).all fun e =>
      !((e.1 == x || e.1 == 111-y) && (e.2 == x || e.2 == 111-y)))
""")
if 'base' in sys.argv:
    print("end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice")
    quit()
for w in range(5):
    n,key,t=112,'patch25_'+str(w),gettree(w)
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
    print(f'theorem {key}Tree : Axis 13 (checkedRegion (retain25 {w}) 0 {n+1} 0 {n+1}) := by')
    print(f'  apply replySound (s:={root})\n  decide +kernel\n#print axioms {key}Tree')
print("end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice")
