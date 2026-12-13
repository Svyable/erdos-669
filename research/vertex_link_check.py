"""Exact geometry and finite-design regression; no external packages."""
from itertools import combinations, product
from math import gcd

def check(test, payload):
    if not test:
        raise AssertionError(payload)

def line(p,q):
    a,b=p[1]-q[1],q[0]-p[0]
    c=-(a*p[0]+b*p[1]); d=gcd(gcd(abs(a),abs(b)),abs(c))
    a,b,c=a//d,b//d,c//d
    return (a,b,c) if a>0 or a==0 and b>0 else (-a,-b,-c)

def traces(points,k):
    lines={line(p,q) for p,q in combinations(points,2)}
    return [frozenset(p for p in points if a*p[0]+b*p[1]+c==0)
            for a,b,c in lines if sum(a*p[0]+b*p[1]+c==0 for p in points)>=k]

def verify(V,B,k):
    V=set(V); n=len(V)
    pairs={frozenset((x,y)):i for i,b in enumerate(B) for x,y in combinations(b,2)}
    check(sum(len(b)*(len(b)-1)//2 for b in B)==len(pairs),'pair disjointness')
    check(all(b<=V and len(b)>=k for b in B),'trace and size')
    leave={x:{y for y in V-{x} if frozenset((x,y)) not in pairs} for x in V}
    d=sum(map(len,leave.values()))
    check(d+sum(len(b)*(len(b)-1) for b in B)==n*(n-1),'global identity')
    check(len(B)*k<=n*((n-1)//(k-1)),'floor incidence')
    for x in V:
        check(len(leave[x])+sum(len(b)-1 for b in B if x in b)==n-1,'vertex identity')
    for a in B:
        h=len(a); o=n-h; cross=sum(len(a&leave[x]) for x in V-a)
        cap=max(0,h-max(0,o-1)//(k-2))
        for x in V-a:
            r=sum(x in b and bool(a&b) for b in B)
            check(r*(k-2)<=o-1,'outside slots')
            check(len(a&leave[x])+r==h,'cross identity')
        check(cross>=o*cap and d>=2*cross,'cross leave')
        check((len(B)-1)*k*(k-1)+h*(h-1)+2*o*cap<=n*(n-1),'anchor budget')
    return d

cases=0
P=list(product(range(3),repeat=2))
for n in range(2,len(P)+1):
    for S in combinations(P,n):
        for k in (3,4,5):
            verify(S,traces(S,k),k); cases+=1
fixture=[(-4,0),(-5,0),(-8,0),(0,0),(1,0),(0,1),(4,2),(10,3)]
B=traces(fixture,3)
check(sorted(map(len,B))==[3,3,3,5],'geometric equality fixture')
check(verify(fixture,B,3)==18,'sharp leave')
# PG(2,3): thirteen abstract points and lines, every pair covered.
# This rules out any universally positive leave fraction for linear packings alone.
V=[v for v in product(range(3),repeat=3) if any(v) and next(x for x in v if x)!=2]
B=[frozenset(v for v in V if sum(x*y for x,y in zip(v,l))%3==0) for l in V]
check(len(V)==len(B)==13 and all(len(b)==4 for b in B),'projective plane fixture')
check(verify(V,B,4)==0,'pair-only zero-defect falsifier')
print(f'PASS {cases} exact geometric families; sharp real 8-point anchor; PG(2,3) zero-leave control')
