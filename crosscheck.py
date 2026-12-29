"""Separate integer implementation: ordinary values, then tensor interpolation.
No import of check.py; visits all ordered sign/interval triples."""
from itertools import product
from functools import lru_cache
from math import prod
M=40000
# Units: 1/1000. Columns: join, 10 * scaled amplitude, weight.
table=[(1000,0,0),(1000,0,0),(1000,0,109),(1000,0,328),
       (997,33,545),(964,396,738),(895,1155,881),(789,2321,949),
       (646,3894,919),(467,5137,767),(252,2772,469),(0,0,0)]
@lru_cache(None)
def sample(s,i): # point i/80
    d=i*500
    if s:return d,495*(80-i),0,0,True
    a,b=divmod(i,4)
    if a>=11:return d,0,0,0,False
    p,t,w=[(4-b)*u+b*v for u,v in zip(table[a],table[a+1])]
    return d,10*p,t,10*w,False
def evaluate(A,B,C):
    x,p,t,w,_=A
    y,q,u,v,_=B
    z,_,_,_,neg=C
    g=M*(x+y-z)-x*y
    def endpoint(r):
        # pair probabilities have denominator Q
        Q=100*M**4
        both=p*q*(100*M*M)+r*t*u*g
        exactly=(p+q)*(100*M**3)-2*both
        touch=both+exactly
        cost=both if neg else exactly
        price=M-z if neg else z
        return 399*price*touch-200*M*(cost+100*w*v*g)
    return endpoint(63),endpoint(100)

# In one dimension beta_1 = 2 f(1/2) - (f(0)+f(1))/2.
def transform(data):
    for stride in (1,3,9):
        for i in range(27):
            a,b=data[i]
            if (i//stride)%3==1:
                u,v=data[i-stride] # already doubled
                r,s=data[i+stride] # not doubled yet
                data[i]=(4*a-u//2-r,4*b-v//2-s)
            else:data[i]=(2*a,2*b)
    return [min(e) for e in data]
indices=list(product(range(3),repeat=3))
@lru_cache(None)
def check(x,y,z,h):
    abc=(x,y,z)
    starts=[a[1] for a in abc]
    j=starts.index(max(starts))
    if 2*starts[j]>sum(starts)+4*h:return 0
    axes=[[sample(s,i+h*k) for k in range(3)] for s,i in abc]
    triples=list(product(*axes))
    f=[0]*27
    for _ in range(3):
        g=transform([evaluate(*a) for a in triples])
        f=[a+b for a,b in zip(f,g)]
        triples=[(b,c,a) for a,b,c in triples]
    if min(f)>=0:return 1
    # Intersect bounds on the multiplier with [0,infinity).
    for k in range(3):
        a,b=0,1
        c,d=1,0
        for r,ix in zip(f,indices):
            slack=sum(starts)+h*sum(ix)-2*(starts[k]+h*ix[k])
            if slack==0 and r<0:break
            if slack<0 and -r*b > -slack*a:a,b=-r,-slack
            if slack>0 and r*d<c*slack:c,d=r,slack
        else:
            if a*d<=b*c:return 2
    if h==1:raise ArithmeticError(abc)
    for child in product(*[[(s,i),(s,i+2)] for s,i in abc]):check(*child,1)
    return 3
if __name__=='__main__':
    counts=[0]*4
    for box in product(list(product(range(2),range(0,80,4))),repeat=3):
        counts[check(*box,2)]+=1
    print('ordered root counts:',counts)
    assert sum(counts)==64000
    print('PASS')
