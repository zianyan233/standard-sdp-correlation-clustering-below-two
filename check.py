"""Integer Bernstein certificate. Run with python3 -B check.py (no packages)."""
from itertools import combinations_with_replacement, product
from functools import lru_cache
P=[1000,1000,1000,1000,997,964,895,789,646,467,252,0]
W=[0,0,109,328,545,738,881,949,919,767,469,0]
DEPTH=1
D=20000 << DEPTH
H=200*D
def knot(s,i):
    x=i*D//20
    p=99*(D-x)//100 if s else P[min(i,11)]*(D//1000)
    t=0 if s else 11*min(p,D-p)//10
    w=0 if s else W[min(i,11)]*(D//1000)
    h=399*(D-x if s else x)
    return x,p,t,w,h-(1-s)*H, (2-3*s)*H-h

def half(a,b):
    assert all((u+v)%2==0 for u,v in zip(a,b))
    return tuple((u+v)//2 for u,v in zip(a,b))

# Twice each mean; bars are polarized (1-x)*variable.
def pair(a,b):
    x,p,t,w,l,k=a
    y,q,u,v,m,h=b
    return (x+y,p+q,t+u,w+v,l+m,k+h,
            (D-x)*u+(D-y)*t,(D-x)*v+(D-y)*w,(D-x)*h+(D-y)*k)

def one(a,b,c):
    _,p,t,w,_,_,tb,wb,_=a
    _,q,u,v,_,_,ub,vb,_=b
    z,_,_,_,l,k,_,_,kb=c
    base=2*D*l*(p+q)+k*p*q
    tax=D*(2*D-z)*w*v-2*wb*vb
    corr=D*kb*t*u-k*tb*ub
    return 100*(D*D*base-H*tax)+min(63*corr,100*corr)

@lru_cache(None)
def coeffs(ab):
    a,b=ab
    return pair(a,a),pair(a,b),pair(b,b)
def split(ab):
    a,b=ab
    m=half(a,b)
    return ((a,m),(m,b))

def certify(box):
    # triangle constraints (one distinct opposite side per row)
    for i in range(3):
        if box[i][0][0]>box[i-2][1][0]+box[i-1][1][0]:return 0
    rows=[]
    for a,b,c in product(*map(coeffs,box)):
        f=one(a,b,c)+one(b,c,a)+one(c,a,b)
        x,y,z=a[0],b[0],c[0]
        rows.append((f,y+z-x,z+x-y,x+y-z))
    if all(row[0]>=0 for row in rows):return 1
    for i in (1,2,3):
        num,den=0,1
        for r in rows:
            if r[0]<0:
                if r[i]>=0:break
                if (-r[0])*den>num*(-r[i]):num,den=-r[0],-r[i]
        else:
            if all(r[0]*den>=r[i]*num for r in rows):return 2
    return 3

counts=[[0]*4 for _ in range(DEPTH+1)]
def visit(box,d):
    mode=certify(box)
    counts[d][mode]+=1
    if mode==3:
        if d==DEPTH:
            print("FAILED",box)
            raise SystemExit(1)
        for sub in product(*map(split,box)):visit(sub,d+1)
if __name__=='__main__':
    assert __debug__
    bins=[(knot(s,i),knot(s,i+1)) for s in (0,1) for i in range(20)]
    for box in combinations_with_replacement(bins,3):visit(box,0)
    print('depth: outside, direct, multiplier, split')
    for i,row in enumerate(counts):
        if sum(row):print(i,row)
    print('PASS')
