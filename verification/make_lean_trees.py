"""Regenerate BaseTrees.lean. Each leaf and budget is checked in Lean."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from switch import templates
_,yes,no=templates(112)
print("""import TreeCheck
namespace Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice
open Search
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192""")
for key,t in [('hit',yes),('miss',no)]:
    num=0
    def emit(tree,dep):
        global num
        if tree[0]=='answer':return 'stop'
        way,k,l,r=tree
        dim='x' if way=='prefix' else 'y'
        if dim=='y':
            k=113-k
            if key=='miss':k=max(0,k-35)
        if key=='miss':k=min(k,77)
        chunk=f'({dim} {k} {emit(l,dep+1)} {emit(r,dep+1)})'
        if dep%4==0:
            num+=1
            name=f'{key}Part{num}'
            print('private def',name,': Search :=',chunk)
            return name
        return chunk
    root=emit(t,0)
    b,h=(112,'true') if key=='hit' else (78,'false')
    print(f'theorem {key}Base : Axis 12 (window {h} 0 {b} 0 {b}) := by')
    print(f'  apply checked (s:={root})\n  decide +kernel\n#print axioms {key}Base')
print("end Audit.PathPeriod.Profile.Windows.Threshold.Depth.Advice")
