#!/usr/bin/env python3
"""Deterministic supplementary tests for the general-uniformity (r >= 4) proof.

Requires Python 3.10 or later (uses int.bit_count). Run without -O:
    python3 scripts/verify_r4.py

These checks verify finite algebraic identities, margin arithmetic, connected
quartic pattern ranks, covered-seed branch identities, marginal lifts, Boolean
sign-moment inequalities, and exact small-host prefix recursions. They do not
by themselves prove the asymptotic theorem.
"""
import sys
if sys.version_info < (3, 10):
    raise SystemExit(
        f"verify_r4.py requires Python 3.10+ (found {sys.version.split()[0]})"
    )
from fractions import Fraction as Q
from itertools import combinations as comb, product, permutations
from math import comb as choose
from functools import lru_cache

if not __debug__:
    raise RuntimeError("run without -O")

def prod(xs):
    out = 1
    for x in xs:
        out *= x
    return out

def subsets(a, k=None):
    a = tuple(a)
    for i in range(len(a)+1 if k is None else min(len(a),k)+1):
        for t in comb(a,i):
            yield frozenset(t)

def margins():
    for r in range(4,101):
        a=r-2
        alpha=Q(1,10)
        b=r-1-alpha     # b=q^(-b) up to logarithms
        assert 2*(2*a-1)>3*a-1
        assert 2*a-(r-1)==a-1 and (3*a-1)-(r-1)==2*a-2
        assert (2*a-1-Q(8,10))+1-(a-1)-(r-1)==-Q(8,10)
        assert 1-2*Q(44,100)>0 and 2*Q(44,100)>Q(4,5)
        assert b-2>=Q(9,10) and b-r/Q(2)>=Q(9,10)
        assert r-1>Q(7,10)*r>Q(r,2)+Q(1,100)
        assert (20*r+1)*Q(99,1000)>Q(r,2)+Q(1,100)
        assert 100*r*alpha>=10*r
        for probes in range(1,100):
            for free in (0,1):
                loss=1-Q(free,probes)
                assert loss in (0,Q(1,2)) or 2*loss-1>=Q(1,3)
                assert probes*loss==probes-free
        # First-hit and shared-probe overlap powers
        for c in range(a+1):
            t=1+2*a-c
            assert (2*(r-1)-t==1+c if c<a else t==r-1)
        for j in range(r+1):
            assert (b-1)*2-(r-j)>Q(1,100) or (r==4 and j==0)
            if r==4:
                mean=b if j==0 else b-1
                assert (b-1)+mean-(r-j)>=Q(4,5)
            else:
                assert 2*(b-1)-(r-j)>=Q(4,5)
        # The three tree replacements (one private coordinate per hit).
        assert 3*r-(r-2)>1 and 3*r+(r-1)-(2*r-3)>1
        assert Q(1,3*3**r)<Q(1,2*3**r)
    print("PASS margins r=4..100, including cut, seed, overlap and tree bounds")

def connected():
    # Exhaust a finite family independently of the tree/cycle argument.
    # Bits 0..3 are roots, 4 is a probe, 5..8 past positions.
    # Find the best coordinate elimination count by subset recursion.
    def mask(idx):
        return sum(1<<i for i in idx)
    n=tree=diagonal=fixed=0
    for npast in range(5):
        new=mask(range(4,5+npast))
        edges=[mask(e) for e in comb(range(5+npast),4)]
        hits=[e for e in edges if e&16 and e&15]
        for k in (1,2,3):
            for group in comb(hits,k):
                union=0
                for e in group:
                    union|=e
                if (union&new)!=new:
                    continue
                # Symmetry of root names. One old root allows at most
                # half a free time per group in a surviving term.
                used=union&15
                if used!=(1<<used.bit_count())-1:
                    continue
                loss=5 if used==1 else 0  # exponents in tenths
                diag=k>1 and all((e&new)==new and new.bit_count()==3 for e in group)
                for test in [0]+[e for e in edges if e&new and e not in group]:
                    words=group+((test,) if test else ())
                    root=(union|test)&15
                    t=10*new.bit_count()-loss
                    @lru_cache(None)
                    def rank(known):
                        return max((1+rank(known|e) for e in words if e&~known),default=0)
                    # A single codimension-one common-link estimate may
                    # improve the supremum by 1/10. It does not multiply
                    # the gain obtained from some other elimination order.
                    sup=max(30*rank(root)-t,1 if diag else 0)
                    assert sup>0,(group,test)
                    n+=1
                    diagonal+=int(diag)
                    J=root
                    while J:
                        fixed+=1
                        assert sup+30*rank(J)-t-10*(root^J).bit_count()>=1,(group,test,J)
                        J=(J-1)&root
                    gap=sup+30*rank(0)-t-10*root.bit_count()
                    if gap<=0:
                        assert gap==0 and not test and (
                            (k==1 and (root,new.bit_count()) in [(1,3),(3,2)]) or
                            (k==2 and root==3 and npast==4 and (group[0]&group[1])==16)
                        ),(group,test,gap)
                        tree+=1
                    rank.cache_clear()
    assert n>1000 and tree>=3 and diagonal>0
    print(f"PASS {n} connected quartic patterns, {fixed} rooted rank checks, "
          f"{tree} borderline tree instances, {diagonal} diagonal cases")

def mobius():
    for n in range(2,10):
        A=list(comb(range(n),2))
        count=[0]*3
        for x,y in product(A,repeat=2):
            count[len(set(x)&set(y))]+=1
        assert count==[choose(n,2)*choose(n-2,2),choose(n,2)*2*(n-2),choose(n,2)]
    # Nine ordinary witnesses, plus two multiple-root exclusions
    W=[(i,j) for i in range(3) for j in range(3)]+[(3,0),(4,0)]
    for hit in subsets(W):
        ordinary=[(i,j) for i,j in hit if i<3]
        excess=len(set(i for i,j in ordinary))-int(bool(hit))
        mob=sum((-1)**len(u) for u in subsets(hit) if u and
                (any(i>=3 for i,j in u) or len({i for i,j in u})>=2))
        assert mob==excess
        w=[sum(y==j for x,y in ordinary) for j in range(3)]
        paid=sum(max(0,v-1) for v in w)
        union=len(set(i for i,j in ordinary))-int(bool(ordinary))
        assert abs(union-paid)<=sum(w[x]*w[y] for x,y in permutations(range(3),2))
    print("PASS overlap counts and 2048 witness masks, including multiple-root exclusions")

def seeds():
    V=frozenset(range(5))
    E=list(map(frozenset,comb(V,2)))
    R=Q(1,50)
    blocked=frozenset(range(4))
    targets=[e for e in subsets(V,4) if len(e)==4 and e!=blocked]
    tested=0
    for B in subsets(E):
        def cover(S):
            return frozenset().union(*(p for p in B if p<=S))
        family=[S for S in subsets(V,4) if S!=blocked and cover(S)==S]
        law={}
        for S in reversed(family):
            law[S]=R**len(S)-sum(v for T,v in law.items() if T>S)
            assert law[S]>=0
        assert sum(law.values())==1
        for S in family:
            assert sum(v for T,v in law.items() if T>=S)==R**len(S)
        for e in targets:
            J=cover(e)
            I=e-J
            lhs=rhs=Q(0)
            for T,w in law.items():
                # Test kernel on the remaining targets, zero on all conflicts.
                left=e-T
                ok=not any(p<=e|T and not p<=T for p in B) and not blocked<=e|T
                if ok:
                    assert J<=T
                    lhs+=w*R**len(left)
                if J<=T and ok:
                    rhs+=w/R**len(J)/R**len(T&I)
            assert lhs/R**4==rhs
            tested+=1
    print(f"PASS all 1024 bad graphs on five vertices, {tested} covered-seed branch identities")

def algebra():
    V=range(7)
    F={frozenset(x) for x in comb(V,4) if sum(x)%4==1}
    m=len(V)
    diag=[]
    for u,v in comb(V,2):
        def f(*args):
            return int(frozenset(args) in F)
        pair=Q(sum(f(u,v,a,z) for a,z in product(V,repeat=2)),m**2)
        fork=Q(sum(sum(f(u,a,c,z) for a,c in product(V,repeat=2))*
                   sum(f(v,a,c,z) for a,c in product(V,repeat=2)) for z in V),m**5)
        diag.append(5**2*pair-5**5*fork)
    def avg(xs):
        return sum(xs)/len(xs)
    centered=[v-Q(3,7) for v in diag]
    var=avg([(x-avg(diag))**2 for x in diag])
    assert var==avg([x*x for x in centered])-avg(centered)**2 and var>0
    P={s:Q(1+sum(s),400) for s in subsets(V,2)}
    U={}
    for s,x in P.items():
        for t,y in P.items():
            U[s|t]=U.get(s|t,0)+x*y
    for e in comb(V,4):
        e=set(e)
        M=sum(x for s,x in P.items() if s<=e)
        assert sum(x for s,x in U.items() if s<=e)==M*M
        A=M-Q(1,678)
        d=Q(89,90)
        assert d/(1+A)-1+M==(d-1)/(1+A)-(A-M)+A*A/(1+A)
    print(f"PASS pair centering, variance={var} on toy host, union products and reciprocal")

def lift():
    for r in range(3,7):
        k=r-1
        m=r
        @lru_cache(None)
        def marginal(xs):
            if len(xs)==k:
                return Q(0 if len(set(xs))<k else 1+sum(x*x for x in xs),13)
            return sum(marginal(tuple(sorted(xs+(v,)))) for v in range(m))/m
        def L(xs):
            return sum((-1)**(k-len(S))*marginal(tuple(sorted(xs[i] for i in S)))
                       for S in subsets(range(r),k))
        for xs in comb(range(m),k):
            assert sum(L(xs+(v,)) for v in range(m))/m==marginal(xs)
    print("PASS marginal lift r=3..6, including discarded repetitions")

def ball():
    for r in range(3,8):
        S=[s for s in subsets(range(8),r) if s]
        coeff=[(7*sum(x*x for x in s)+3*len(s))%11-5 for s in S]
        values=[sum(c*prod(signs[x] for x in s) for c,s in zip(coeff,S))
                for signs in product((-1,1),repeat=8)]
        v2=sum(x*x for x in coeff)
        assert sum(values)==0 and sum(x*x for x in values)==256*v2
        assert sum(x**4 for x in values)<=256*3**(2*r)*v2**2
        assert Q(sum(abs(x) for x in values),256)**2*3**(2*r)>=v2
    print("PASS exact sign moments and norm inequalities on five Boolean polynomials")

def prefix():
    # Exact small-host likelihoods. Index times from 0. The history includes
    # nulls (-1), the past set does not. No asymptotic stopping thresholds.
    m=7
    V=tuple(range(m))
    F={frozenset(x) for x in [(0,1,2,3),(0,1,2,4),(1,3,4,6),(0,3,5,6)]}
    B={frozenset(x) for x in [(2,5),(4,5)]}
    @lru_cache(None)
    def allowed(S):
        return not any(e<=S for e in F|B)
    def can(A,x):
        return x not in A and allowed(A|{x})
    # Each entry is history, weight history, probability
    tree=[[ ((),((Q(1),)*m,),Q(1)) ]]
    def law(W):
        row=tuple(x/(2*m) for x in W)
        assert sum(row)<=1
        return row+(1-sum(row),)
    def past(path):
        return frozenset(path)-{-1}
    @lru_cache(None)
    def forbidden(A,x):
        return frozenset(z for z in V if z==x or frozenset((x,z)) in B or
                any(frozenset((x,z,*D)) in F for D in comb(A,2)))
    def hazards(A,P):
        return [sum(P[z] for z in forbidden(A,x)) for x in V]
    for i in range(4):
        level=[]
        for path,wh,w in tree[-1]:
            A=past(path)
            W=wh[-1]
            P=law(W)
            h=hazards(A,P)
            for z in V+(-1,):
                if not P[z]:
                    continue
                nxt=tuple(W[x]*int(z not in forbidden(A,x))/(1-h[x]) for x in V)
                level.append((path+(z,),wh+(nxt,),w*P[z]))
        assert sum(w for _,_,w in level)==1
        tree.append(level)

    def support(path,acts,probes):
        i=len(path)
        if any(path[t]!=x for t,x in acts if t<i):
            return False
        seq=[x for x in path if x!=-1]+[x for t,x in acts if t>=i]
        if len(seq)!=len(set(seq)) or not allowed(frozenset(seq)):
            return False
        for t,x in probes:
            earlier=past(path[:t])|frozenset(y for k,y in acts if i<=k<t)
            if not can(earlier,x):
                return False
        return True

    def value(path,wh,acts,probes):
        if not support(path,acts,probes):
            return Q(0)
        i=len(path)
        return (prod(2*m if t<i else wh[-1][x] for t,x in acts)*
                prod(wh[min(t,i)][x] for t,x in probes))
    def M(i,acts,probes):
        return sum(w*value(path,wh,acts,probes) for path,wh,w in tree[i])
    cases=[(((1,0),(2,1),(3,3)),()),(((0,6),(3,3)),((2,0),(2,5))),
           (((2,6),),((2,1),(3,0))),(((1,2),(3,4)),((0,1),(3,6))),
           ((),((3,2),(3,5))),(((2,1),(3,2)),((2,3),(2,4)))]
    active=0
    for acts,probes in cases:
        assert M(0,acts,probes)==1
        for i in range(4):
            result=Q(0)
            for path,wh,w in tree[i]:
                pre=value(path,wh,acts,probes)
                if not pre:
                    continue
                P=law(wh[-1])
                A=past(path)
                h=hazards(A,P)
                live=[x for t,x in acts+probes if t>i]
                if any(t==i for t,x in acts):
                    g=0
                else:
                    g=0
                    for z in V:
                        if not P[z]:
                            continue
                        bad=any(z in forbidden(A,x) for x in live)
                        future=[x for t,x in acts if t>i]
                        sets=[future]+[[x]+[y for k,y in acts if i<k<t]
                                       for t,x in probes if t>i]
                        bad |= any(frozenset((z,*R,*D)) in F
                                   for group in sets for k in (2,3)
                                   for R in comb(group,k) for D in comb(A,3-k))
                        assert bad==(not support(path+(z,),acts,probes))
                        g+=P[z]*bad
                result+=w*pre*(1-g)/prod(1-h[x] for x in live)
                active+=1
            assert result==M(i+1,acts,probes)

    # Identity (7), including one shared past position, separate probes
    # at the same time, and a forced step. Integrate the probe sums and
    # real-label sums against independent uniform counting measures.
    tested=0
    for i,acts,probes,hits in [
        (2,((3,3),),(),[(3,(0,1),0)]),
        (2,((2,6),(3,4)),(),[(4,(0,1),0)]),
        (2,((2,3),(3,4)),(),[(3,(0,1),0),(4,(0,1),0)]),
        (2,((2,3),(3,4)),(),[(3,(0,1),0),(4,(0,1),1)]),
        (3,((3,3),),(),[(3,(0,1),0),(3,(1,2),1)]),
        (2,((0,0),(3,3)),((3,4),),[(3,(0,1),0)])]:
        h=1+max(j for _,_,j in hits)
        old=dict(acts)
        times=sorted({t for _,pair,_ in hits for t in pair if t not in old})
        lhs=rhs=Q(0)
        for path,wh,w in tree[i]:
            pre=value(path,wh,acts,probes)
            if not pre:
                continue
            P=law(wh[-1])
            for Z in product(V,repeat=h):
                if all(frozenset([x,Z[j]]+[path[t] for t in pair]) in F
                       for x,pair,j in hits):
                    lhs+=w*pre*prod(P[z] for z in Z)
        for labels in product(V,repeat=len(times)):
            slots=tuple(zip(times,labels))
            prev=dict(acts+slots)
            for Z in product(V,repeat=h):
                if all(frozenset([x,Z[j]]+[prev[t] for t in pair]) in F
                       for x,pair,j in hits):
                    rhs+=M(i,acts+slots,probes+tuple((i,z) for z in Z))/(2*m)**(h+len(times))
        assert lhs==rhs and lhs>0,(lhs,rhs,hits)
        tested+=1
    print(f"PASS prefix recursion on {active} active histories, {tested} nonzero probe insertion tests")

if __name__=="__main__":
    for check in (margins,mobius,connected,seeds,algebra,lift,ball,prefix):
        check()
    print("ALL FINITE CHECKS PASSED")
