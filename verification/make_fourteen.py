"""Emit complete reply trees. All leaf checks are performed by Lean."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from advice import template109, group_tree
print("""import AuditLeaves
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Reply
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384""")
for key,n,fn,t in [('short',109,'(fun _ => false)',template109()),
                     ('alpha',112,'groupA',group_tree(0)),('beta',112,'groupB',group_tree(1))]:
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
