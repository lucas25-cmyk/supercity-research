"""Produce an optimal reusable fixed suite. Input U is the effective register threshold.
Example: python -I -B checks/suite51.py 10 11 2 3 7 --probe 1 8
Intervals are written with inclusive endpoints and wrap from a to 1 when needed.
"""
import argparse,json
def plans(a,U,B):
    if a<1 or B<0:raise ValueError('Need a positive alphabet and a nonnegative budget')
    if U<=0:return []
    L,k=divmod(U-1,a);k+=1
    if B<L:return []
    if L==0:
        if not B:return [(k,a)]
        if k<=2:return [(r,a) for r in range(1,k+1)]
        return [(r,a) for r in range(2,k+1)]+[(k,r) for r in range(1,k-1)]
    if L==1:
        if B==1:
            if k==a:return [(a,a)]
            return [(k,r) for r in range(k,a)]+[(r,a) for r in range(k+1,a+1)]
        return ([(r,r) for r in range(1,k+1)]+([(a,a)] if k<a else [])+
                [(k,r) for r in range(k+1,a)]+[(r,a) for r in range(k+1,a)])
    return [(r,r) for r in range(k if B==L else 1,a+1)]
def mask(a,v,u):
    if not 1<=v<=a or not 1<=u<=a:raise ValueError('Endpoint out of range')
    return ((1<<u)-(1<<(v-1))) if v<=u else ((1<<a)-(1<<(v-1)))|((1<<u)-1)
def realize(a,U,v,u):
    if v==u+1:v,u=1,a
    y=u%a
    h=y+1+(v-y-1)%a
    if h>U:raise ValueError('Unrealizable interval')
    return (y,(U-h+a-1)//a,v)
def answer(a,U,y,n,v,S):
    # Independent simulation for the compact witness. The alternating suffix can be enormous.
    if n>100000:raise ValueError('Use the compressed descriptor for this suffix')
    def J(t,r):return t+1+(r-t-1)%a
    x=max([0]+[J(y,r) for r in S])
    for j in range(n):
        if j%2:x=max(x,J(y,v))
        else:y=max(y,J(x,v))
    return max(x,y)>=U
def decode(letters,bits,target):
    union=0;out=False
    for x,b in zip(letters,bits,strict=True):
        if x&target==x:
            union|=x
            out=out or bool(b)
    if union!=target:raise ValueError('Outside the information recorded by this suite')
    return int(out)
def run(a,U,B,S,probe=None):
    if any(r<1 or r>a for r in S):raise ValueError('Residue out of range')
    P=plans(a,U,B);support=sum(1<<(r-1) for r in set(S))
    F=[mask(a,*p) for p in P]
    Y=[int(bool(x&support)) for x in F]
    rows=[]
    for (v,u),bit in zip(P,Y):
        y,n,r=realize(a,U,v,u)
        if int(y>0)+n>B:raise RuntimeError('Budget exceeded')
        if n<=100000 and int(answer(a,U,y,n,r,S))!=bit:raise RuntimeError('Incorrect realization')
        rows.append(dict(ends=[v,u],prefix_colour_2_residue_or_zero=y,
                         suffix_alternating_from_colour_2_length=n,suffix_residue=r,reject=bit))
    result=dict(alphabet=a,effective=U,budget=B,N=len(P),outcomes=Y,tests=rows)
    if probe is not None:
        v,u=probe
        y,n,_=realize(a,U,v,u)
        if int(y>0)+n>B:raise ValueError('Requested interval needs a larger budget')
        result['probe']=probe
        result['inferred_rejection']=decode(F,Y,mask(a,v,u))
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('a','U','B'):p.add_argument(k,type=int)
    p.add_argument('S',type=int,nargs='*')
    p.add_argument('--probe',type=int,nargs=2)
    print(json.dumps(run(**vars(p.parse_args())),indent=1))

