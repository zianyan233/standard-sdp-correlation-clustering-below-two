"""Regression and falsification checks; not a substitute for the box proof."""
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import re
import check as b
import crosscheck as c

assert __debug__
tex=Path('paper/main.tex').read_text()
blocks=re.findall(r'\\begin\{verbatim\}\n(.*?)\\end\{verbatim\}',tex,re.S)
assert len(blocks)==2 and ''.join(blocks)==Path('check.py').read_text()
for var,row in [('p',b.P),('w',b.W)]:
    assert ('1000'+var+'&'+'&'.join(map(str,row))) in tex
print('TeX rule and executable appendix match check.py')
for s,i in product(range(2),range(21)):
    x,p,t,w,l,k=b.knot(s,i)
    assert (x,p,t,w,s)==c.sample(s,4*i)
    assert Q(x,b.D)==Q(i,20)
    assert 0<=p<=b.D and 0<=10*t<=11*min(p,b.D-p)
    assert t==0 or Q(121,100)*(1-(1-Q(x,b.D))**2)<1
    if s:assert (Q(p,b.D),t,w)==(Q(99,100)*(1-Q(i,20)),0,0)
    else:assert 10*t==11*min(p,b.D-p)
    h=Q(399,200)*(1-Q(i,20) if s else Q(i,20))
    assert (Q(l,b.H),Q(k,b.H))==(h-(1-s),2-3*s-h)
print('42 signed knots: budget, admission, amplitude and padding PASS')
# Check both possible attacks on the two half-length legs.
p,t,w=[Q(v,b.D) for v in b.knot(0,10)[1:4]]
r=Q(63,100)
a=Q(399,200)
for desc,t1,w1 in [('full',t,w),('independent',Q(0),w),('no-square',t,Q(0))]:
    neg=(a-2)*p-(p*p-r*t1*t1/4)+w1*w1/4
    pos=(a-2)+2*(p*p+3*r*t1*t1/4)-3*w1*w1/4
    print(desc,'unit negative base:',neg,'zero positive base:',pos)
    assert (min(neg,pos)>=0)==(desc=='full')
# A complete metric LP counterexample family would be fatal if PSD were omitted.
# In K_m,m the test vector (+1,...,+1,-1,...,-1) has q = 2m - m^2.
m=6
assert 2*m-m*m<0
print('K_6,6 half-length crossing / unit within: Gram quadratic form',2*m-m*m)
# Literal 4-leaf star, all labelings, not just symmetric ones.
best=min(sum(f[0]!=f[i] for i in range(1,5))+
         sum(f[i]==f[j] for i in range(1,5) for j in range(i+1,5))
         for f in product(range(5),repeat=5))
assert best==3
print('Four-leaf star: optimum',best,'feasible SDP cost 2')
