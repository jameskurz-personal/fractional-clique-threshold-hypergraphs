#!/usr/bin/env python3
"""Local certificates for UPGRADE_V2, standard library only.
Run python3 diagrams_v2.py > receipts_v2.txt.  --tables emits Markdown.
Edges of size 1/2/3 are a bad set, forbidden graph, or missing triple.
Integers measure powers of q^(-1/1000), ignoring constants, logs and L.
The recursive bounds apply to nonnegative integrals, not signed identities.
"""
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("enable assertions")
T, P, BAD, DIAG = 1000, 2000, 1900, 10000
targets = (950,1045,2800)    # sup, one given, global
records = defaultdict(list)
tables = []
def log(group,*args):
    records[group].append(' '.join(map(str,args)))
def num(t):
    return ('-' if t<0 else '')+str(abs(t)//T)+('.%03d'%(abs(t)%T)).rstrip('0').rstrip('.')
def triple(t):
    return '/'.join(map(num,t))
def edges(*words):
    assert all(len(set(w))==len(w) for w in words)
    return frozenset(frozenset(w) for w in words)
def vertices(E):
    return frozenset().union(*E)
def fmt(E):
    return ' '.join(sorted(''.join(sorted(e)) for e in E)) or '-'
@lru_cache(None)
def terminal(E, fixed):
    # Recognize the precise integrals T and S, with all auxiliary
    # variables free. Only the named fixed good root is used.
    if len(E)<3 or not fixed: return 0
    score=0
    for r in sorted(fixed & vertices(E)):
        for e in E:
            if len(e)!=3 or r not in e or (e-{r}) & fixed: continue
            for a,z in permutations(sorted(e-{r})):
                for g in E:
                    if len(g)!=3 or a not in g or (g & e)!={a} or g & fixed: continue
                    st=g-{a}
                    if st|{z} in E: score=4100
                    for y in vertices(E)-fixed-e-st:
                        if {y,a,z} in E and st|{y} in E: return 6100
    return score
@lru_cache(None)
def peel(E, fixed):
    # Keep one incident constraint, remove every incident constraint.
    # Unused fixed variables have no effect.
    best=0
    for x in sorted(vertices(E)-fixed):
        gain=max(BAD if len(e)==1 else P for e in E if x in e)
        rest=frozenset(e for e in E if x not in e)
        best=max(best,gain+peel(rest,fixed & vertices(rest)))
    if best<6100: best=max(best,terminal(E,fixed))
    return best
def bound(E,fixed=''):
    return peel(E,frozenset(fixed)&vertices(E))
@lru_cache(None)
def certificate(E,fixed):
    """Recover a reproducible integration order and check it locally.
    Characters before a terminal test name the integrated vertices.
    Lowercase letters give factors p (or 3p), uppercase letters a unary bound.
    """
    target=peel(E,fixed)
    if target==0:
        assert not vertices(E)-fixed
        return '.'
    for x in sorted(vertices(E)-fixed):
        rest=frozenset(e for e in E if x not in e)
        F=fixed & vertices(rest)
        for gain in (P,BAD):
            if gain+peel(rest,F)!=target: continue
            if not any(x in e and (len(e)>1)==(gain==P) for e in E): continue
            return (x if gain==P else x.upper())+certificate(rest,F)
    # A second recognition method verifies any non-leaf certificate.
    assert target in (4100,6100)
    for root in sorted(fixed):
        for v in permutations(sorted(vertices(E)-fixed),4 if target==4100 else 5):
            if target==4100:
                a,z,s,t=v
                pattern=edges(root+a+z,a+s+t,z+s+t)
                kind='T'
            else:
                a,z,y,s,t=v
                pattern=edges(root+a+z,y+a+z,a+s+t,y+s+t)
                kind='S'
            if pattern<=E:
                return '/'+kind+'('+root+','+''.join(v)+')'
    raise AssertionError((E,fixed,target))
def proof(E,fixed):
    return certificate(E,frozenset(fixed)&vertices(E))
def certify(group,label,E,roots,t,extra=0,seed=False,uniform=False):
    # In seed mode no displayed good root needs a conditional estimate.
    # The graph B is arbitrary of bounded degree for each fixed seed.
    fixed={r:bound(E,r)+extra-t*T for r in roots} if not seed else {}
    s=bound(E,roots)+extra-t*T
    m=bound(E)+extra-t*T
    a=(s,min(fixed.values(),default=m),m)
    if seed:
        # Restore the bad seed to the domain of the triple error. Fixing
        # that seed costs m, fixing a good root costs at most s+BAD.
        a=(s,min(m,s+BAD),m+BAD)
        label+=' [seed restored]'
    if uniform or s>=2000:
        margin='U+'+num(s-1950)
        assert s>=2000,(label,a)
    else:
        diff=tuple(x-y for x,y in zip(a,targets))
        margin='D+'+triple(diff)
        assert min(diff)>0,(label,a,diff,fixed)
    log(group,label,'I='+fmt(E),'fixed='+roots,'t='+str(t),'extra='+num(extra),
        'rates='+triple(a),margin,','.join(r+':'+num(f) for r,f in fixed.items()),
        'peel[sup='+proof(E,roots)+',avg='+proof(E,'')+
        ''.join(','+r+'='+proof(E,r) for r in fixed)+']')
    return triple(a),margin

# (1) applied to D1-D4 and both moments. h,i stand for any other
# prescriptions. Allow a superset of actual possible time orders.
examples=[
    ('D1','uaz','u','a','z',1,1),
    ('D2','uvz','uv','','z',1,1),
    ('D3','uaz vbz','uv','ab','z',3,2),
    ('D4','uaz vbw','uv','ab','zw',3,2),
    ('M1','uaz yaz','uy','a','z',3,2),
    ('M2','uaz yaz ubw ybw','uy','ab','zw',5,3)]
def comparison():
    for name,pattern,base,draw,probe,t,k in examples:
        E=edges(*pattern.split())
        ext='hi'
        actual=draw+base+ext
        roots=base.replace('y','')+ext
        new=draw+probe
        def test(label,more=edges(),extra=0,seed=False):
            got=certify('comparison/'+name,name+' '+label,E|more,roots,t,extra,seed)
            # Prove the stronger pre-loss rates in the text as well.
            if label.startswith('C'):
                assert bound(E|more)>=P*(k+2)
                assert all(bound(E|more,r)>=P*(k+2)-1900 for r in roots)
            if label.startswith(('F','B')):
                assert bound(E|more)>=P*(k+1)
                if not seed: assert all(bound(E|more,r)>=P*(k+1)-1900 for r in roots)
            if label.startswith('bad'):
                assert bound(E|more)>=P*k+BAD
                assert all(bound(E|more,r)>=P*k+BAD for r in roots)
            return got
        assert bound(E,roots)>=P*k
        for err in ('Taylor','skips','pair-exclusions','off-diagonal','fixed-past',
                    'free-discounts','equality-hazard','forced-denominator','stop','graph-hazard'):
            test(err,extra=T)
        for x in new:
            test('bad-'+x,edges(x))
            test('excluded-'+x,edges(x))  # dominated by BAD if exclusion size O(p)
        for x,y in combinations(new+base+ext,2):
            if x not in new: continue
            test('C'+x+y,edges(x+'st',y+'st'),-2*T)
            # Equality costs 1/m, all other constraints discarded.
            certify('comparison/'+name,'equal '+x+y,edges(),roots,t,DIAG,uniform=True)
        for c in combinations(actual,3):
            if set(c).isdisjoint(draw): continue
            if {'u','y'}<=set(c):
                log('retained',name,'C* removes F'+''.join(c))
            else: test('F-actual-'+''.join(c),edges(c))
        for z in probe:
            for x,y in combinations(draw+ext,2):
                test('F-probe-'+z+x+y,edges(z+x+y))
        for x,y in combinations(actual,2):
            if x in draw: test('B-actual-'+x+y,edges(x+y),seed=True)
        for z in probe:
            for x in draw+ext: test('B-probe-'+z+x,edges(z+x),seed=True)

# Every slot other than i,h denotes an actual position. Map coincident
# actual roles to the same letter before enumerating weak time orders.
# Strict chains impose all essential inequalities. Non-strict constraints
# permit all unused chronologies as upper bounds.
@lru_cache(None)
def orders(chains,reserved):
    slots=set(''.join(chains))
    # Enumerate linear extensions with ties. At most one actual per block.
    pred={v:set() for v in slots}
    for chain in chains:
        for x,y in zip(chain,chain[1:]): pred[y].add(x)
    def walk(left,path):
        if not left:
            yield tuple(path)
            return
        ok=sorted(v for v in left if not pred[v]&left)
        for n in range(1,min(3,len(ok))+1):
            for block in combinations(ok,n):
                if len(set(block)-{'i','h'})>1: continue
                yield from walk(left-set(block),path+[''.join(block)])
    return tuple(('<'.join(o),sum(not set(b)&set(reserved) for b in o))
                 for o in walk(slots,[]))
def chart(title):
    tables.append(['#### '+title,'','|Family|Past or overlap|Integral|Fixed|t|Rates|Slack|',
                   '|---|---|---|---|---:|---|---|'])
def row(family,label,word,roots,chains,main=False,detail=''):
    E=edges(*word.split())
    os=orders(tuple(chains.split()),roots)
    assert os,(family,label,chains)
    t=max(n for _,n in os)
    key=family+' '+label
    assert set(roots)<=set(chains.replace(' ',''))
    for o,n in os:
        assert n<=t
        log('orders',key,detail,o,'t='+str(n),'extra decay='+str(t-n))
        # A probe time otherwise free can equal an unused prescription
        # in E. Choose the tied blocks, naming these unused roots in
        # time order. Their labels and the order of all other unused
        # roots have no bearing on the integral.
        if family not in ('D1','D2','D3','D4'):
            blocks=o.split('<')
            eligible=[i for i,b in enumerate(blocks) if set(b)<=set('ih')]
            for size in range(1,min(3-len(roots),len(eligible))+1):
                for ids in combinations(eligible,size):
                    tied=blocks[:]
                    for rank,idx in enumerate(ids):
                        tied[idx]+='XY'[rank]
                    assert 0<=n-size<t
                    log('unused-ties',key,'<'.join(tied),'t='+str(n-size),
                        'extra decay='+str(t-n+size))
    if main:
        assert bound(E,roots)>=t*T+T
        rate,slack='main','see (1)'
    else:
        rate,slack=certify('indices',key,E,roots,t)
    tables[-1].append(f'|{family}|{label}|\x60{word}\x60|\x60{roots}\x60|{t}|{rate}|{slack}|')
def sub(words,**mapping):
    return words.translate(str.maketrans(mapping))
def indices():
    chart('Past indices in D')
    row('D1','free','uaz','ru','aru',True) # i denotes the probe, r prescribed at it
    # D1 has a prescribed probe time. Use a single actual time r.
    row('D1','fixed','usz','rsu','sru')
    row('D2','none','uvz','uv','iu iv',True)
    # The common probe in D3 is one variable. The two probes in D4
    # remain independent even though their time is the same.
    for name,probe in [('D3','z'),('D4','w')]:
        for a,b in [('a','b'),('a','a'),('r','b'),('a','r'),('r','r'),('r','s')]:
            if a==b and name=='D3':
                log('impossible','D3 a=b excluded by off-diagonal sum',a)
                tables[-1].append('|D3|'+a+','+b+'|excluded by the distinct-position sum|—|—|zero|exact|')
                continue
            word=sub('uaz vb'+probe,a=a,b=b)
            roots='uv'+''.join(sorted({a,b}&set('rs')))
            row(name,a+','+b,word,roots,sub('aiu biv',a=a,b=b),a+b=='ab')
    chart('Single factors, union corrections and simultaneous hits')
    for a in 'ar':
        f='r' if a=='r' else ''
        def single(name,word,chains,roots,main=False):
            row(name,a,sub(word,a=a),roots+f,sub(chains,a=a),main)
        single('M1','uaz yaz','aiyu','u',a=='a')
        single('two free hits','uaz yaz kaz','aiyku','u')
        single('already paid','uaz yaz vaz','aiyu ivu','uv')
    chart('Products at one intermediate time')
    for name,v in [('M2','u'),('different roots','v')]:
        for a,b in [('a','b'),('a','a'),('r','b'),('a','r'),('r','r'),('r','s')]:
            roots='u'+('v' if v=='v' else '')+''.join(sorted({a,b}&set('rs')))
            row(name,a+','+b,sub('uaz yaz vbw ybw',a=a,b=b,v=v),roots,
                sub('aiyu bhyv',a=a,b=b,v=v),name=='M2' and a+b=='ab')
    chart('Products at distinct free times, first y then k')
    for v in 'uv':
        for a,b in [('a','b'),('a','a'),('a','y'),('r','y'),('a','r'),
                    ('r','b'),('r','r'),('r','s'),('a','u'),('r','u')]:
            if b==v: continue
            roots='u'+('v' if v=='v' else '')+''.join(sorted({a,b}&set('rs')))
            row('v=u' if v=='u' else 'v!=u',a+','+b,sub('uaz yaz vbw kbw',a=a,b=b,v=v),roots,
                sub('aiyu bhkv yk',v=v,a=a,b=b))
    chart('Product with the free discount paid by y')
    for a,b in [('a','b'),('a','a'),('k','b'),('a','r'),('k','r'),
                ('r','b'),('r','r'),('r','s')]:
        roots='u'+''.join(sorted({a,b}&set('rs')))
        row('E2' if a+b=='kb' else 'paid by y',a+','+b,
            sub('uaz yaz ybw kbw',a=a,b=b),roots,sub('aiyu bhky',a=a,b=b))
    assert not orders(('aiyu','khky'),'u')
    log('impossible','second past=k implies k<h<k')
    tables[-1].append('|paid by y|any,k|empty by $k<h<k$|—|—|zero|exact|')

def completeness():
    # Independently assign each past position a free or fixed identity.
    # Canonicalize names in first-occurrence order, then compare to rows.
    for fam in ['D3','D4','M2','different roots','v=u','v!=u','paid by y']:
        pool='abrs'
        expected=set()
        left=pool+('k' if fam=='paid by y' else '')
        right=pool+('y' if fam.startswith('v') else '')+('u' if fam=='v!=u' else '')
        for x,z in product(left,right):
            if fam=='D3' and x==z: continue
            ren={}
            for pair in ['ab','rs']:
                for a in (x,z):
                    if a in pair and a not in ren:
                        ren[a]=pair[len(set(ren)&set(pair))]
            expected.add(ren.get(x,x)+','+('b' if z in 'ab' and z!=x else ren.get(z,z)))
        shown=[line.split('|')[2] for table in tables for line in table
               if (line.startswith('|'+fam+'|') or (fam=='paid by y' and line.startswith('|E2|'))) and '|zero|' not in line]
        assert sorted(expected)==sorted(shown),(fam,expected,shown)
        log('partitions',fam,*sorted(expected))
    for n in (1,2,3,4):
        # At a single z, index rows are masks of the three root hits.
        for masks in product(range(8),repeat=n):
            hits=[(a,u) for a in range(n) for u in range(3) if masks[a]>>u&1]
            excess=len({a for a,u in hits})-int(bool(hits))-len(hits)+len({u for a,u in hits})
            pairs=sum(a!=b and u!=v for (a,u),(b,v) in combinations(hits,2))
            triples=sum(len({a for a,u in c})>1 for c in combinations(hits,3))
            assert abs(excess-pairs)<=3*triples
        log('hit-patterns','indices',n,'masks',8**n)
    # Inclusion-exclusion for each shared payment at fixed (a,z).
    for d in range(9):
        for paid in (0,1):
            diff=d-int(d>0 and not paid)
            assert 0<=diff<=comb(d,2)+paid*d
            log('union','hits',d,'prior payment',paid,'excess',diff)

def other_errors():
    def test(label,pat,roots,t,extra=0,seed=False):
        certify('other',label,edges(*pat.split()),roots,t,extra,seed)
    for name,w,r,t in [('first','uaz yaz','u',2),('second','uaz yaz ubw ybw','u',4)]:
        test(name+' omitted times (fixed, repeated or tied)',w,r,t)
    test('E1 restore prescribed j','uaz yaz','u',2)
    test('E1 forbidden pair incident','uvy ust yst','uv',3)
    test('E1 forbidden pair external','vry ust yst','uvr',3)
    test('E1 equality with any root','','u',3,DIAG+P)
    test('E1 other seeded pair','vy ust yst','uv',3,seed=True)
    # Neither of these terms may be thrown away as an error.
    for why,patt in [('bad y','y ust yst'),('B(u,y)','uy ust yst')]:
        E=edges(*patt.split())
        assert bound(E,'u')==4000
        log('retained',why,'sup decay',num(bound(E,'u')-3000),'keep in singleton')
    for name in ['A times loss','A squared','injection prefactor','A difference times loss']:
        test(name,'uaz yaz','u',3,T)
    # Diagonal and off-diagonal C errors and pair exclusions.
    for name,pat,r,t in [('skipped diagonal','uaz vaz','uv',1),
                         ('three indices','uaz vbz vcz','uv',4),
                         ('two indices','uaz vaz ubz','uv',3),
                         ('pair-pair','uvz urz','uvr',1),
                         ('pair-free','uvz uaz','uv',2),
                         ('pair-fixed','uvz urz','uvr',1),
                         ('mixed hits','uaz vrz','uvr',2),
                         ('fixed-fixed','urz vsz','uvrs',1)]:
        test(name,pat,r,t)
    test('quadratic diagonal','uaz vaz','uv',2,T)
    test('three indices one fixed','urz vbz vcz','uvr',3)
    test('three indices two fixed','urz vsz vcz','uvrs',2)
    test('three fixed hits','urz vsz utz','uvrst',1)
    # All root-identification patterns on three hits. Each hit at
    # a repeated index must involve a different root.
    for past in ['abc','aab','aba','abb']:
        for rr in ['uuu','uuv','uvu','uvv','uvw']:
            if len(set(zip(past,rr)))<3: continue
            different=sorted(set(past))
            for mask in range(1<<len(different)):
                prescribed=''.join(x for j,x in enumerate(different) if mask>>j&1)
                roots=''.join(sorted(set(rr)))+prescribed
                pat=' '.join(x+a+'z' for x,a in zip(rr,past))
                certify('three-hits',past+' '+rr+' fixed='+prescribed,
                        edges(*pat.split()),roots,1+len(different)-len(prescribed))
    for name,pat,r,t in [('B-B','uz vz','uv',1),('B-free','uz vaz','uv',2),
                         ('B-fixed','uz vrz','uvr',1),('B-pair','uz uvz','uv',1)]:
        test(name,pat,r,t,seed=True)
    # Scalar exponent checks. Uniform threshold changes in F only.
    for term,rate,goal in [
        ('A I drift over p',P-T,0),('A I diagonal drift over p',2*P-T-2900,0),
        ('A total variance over tolerance squared',2*(P-T)-T-880,0),
        ('A I variance over p squared',2*(P-T)-T,0),
        ('A J variance over (qp) squared',T,0),
        ('A integrated discount',2*P-3*T,0),
        ('B Taylor',2*P-3*T,980),('B skips and off-diagonal',P-T,980),
        ('C cubic',3*P-4*T,1950),('C omitted quadratic',2*P-2*T,1950),
        ('C quadratic times off-diagonal',2*P-2*T,1950),
        ('C equality',DIAG-T,1950),('C coarse squared',2*980,1950),
        ('D single regularity',4000-T,1950),('D double regularity',P+4000-3*T,1950),
        ('D single diagonal',DIAG-T,1950),('D double diagonal',DIAG-3*T,1950),
        ('E1 singleton cap',2*P-3*T,980),('E1 mixed cap',2*P-3*T,980),
        ('E2 first past equals k conditional',4*P-1900-5*T,1045),
        ('E2 first past equals k mean',4*P-5*T,2800),
        ('F change of estimate',BAD+980-T,1850),('F two extra',BAD+P-2*T,1850),
        ('F one extra mean',P+BAD-T,2800),('F single bad global',1100+BAD,2800),
        ('F two bad conditional',980+BAD,1045),('F two bad global',980+2*BAD,2800),
        ('F fixed good with bad seed',BAD+980,1045),
        ('F single bad conditional',1100,1045),('G reciprocal',1960,1900),
        ('G singles and mixed pairs',1960-T,0),
        ('G j=0',min(3600,950+2800)-3000,20),('G j=1',min(3600,980+1045)-2000,20),
        ('G j=2',1960-1000,20),('G j=3',1960,20),('G tail',6000*(20-10),40000),
        ('H second pass',3*P,4000),
        ('H sampling variance over tolerance squared',DIAG-8000,0),
        ('H demand perturbation',P,1800)]:
        assert rate>goal
        log('scalar',term,num(rate),'>',num(goal))

def class_examples():
    # A cell represents a whole atomless blow-up class. Repeated class
    # labels are permitted. The extra root u has measure zero.
    for case,ks in [('E1',[7,11,17,23]),('E2',[5,7,11,17,23,53])]:
        for k in ks:
            n=k+(case=='E1')
            V=range(n)
            def F(a,b,c):
                x,y,z=sorted((a,b,c))
                if z==k: return y<k and (x==y or (x+y)%k==1)
                return (x+y+z)%k==0 or (case=='E2' and x==z)
            def U(a,b):
                return max(a,b)<k and ((a+b)%k==1 if case=='E1' else a==b)
            links=[{(a,b) for a in V for b in V if F(x,a,b)} for x in V]
            common=[[len(A&B) for B in links] for A in links]
            A={(a,b) for a in V for b in V if U(a,b)}
            D=max(sum(F(x,y,z) for z in V) for x in V for y in V)
            assert D<=2
            def diag(L): return sum(common[a][z] for a,z in L)
            def second(L): return sum(common[a][y] for y in V for a,z in L & links[y])
            if case=='E1':
                tu,ty,hu=diag(A),diag(links[k]),second(A)
                assert (tu,ty,hu)==(5*k-2,k*k+8*k-6,3*k+7)
                row=sum(len(A&L) for L in links)
                star=sum(not U(a,k) for a,z in A & links[k])
                assert star==len(A&links[k])==k and row==2*k
                assert Q(star,n**3)==Q(k,n**3)
                log('examples',case,k,'raw k^3 T_u,T_Y, k^4 S_u, k^2 Y-mass, share',
                    Q(tu,k),Q(ty,k),Q(hu,k),Q(star,k),Q(star,row),
                    'normalized T_u,T_Y,S_u,Y-mass',Q(tu,n**4),Q(ty,n**4),Q(hu,n**5),Q(star,n**3))
            else:
                s=second(A)
                assert s==k*k+2*k-2 and D==2
                assert all(second({(a,a)})==k+2 for a in range(1,k))
                ratio=Q(s,16*k)
                assert ratio>=Q(k,16)
                scaled=Q(s,k**2)
                assert scaled==1+Q(2,k)-Q(2,k*k)
                assert scaled*k/16==ratio
                log('examples',case,k,'k^3 S_u',scaled,'S_u/(2/k)^4',ratio)
    # Use q=2^e with 1/2 < log 2 < 1 and rational brackets for p.
    # Check symbolic count formulas at large scales, with q^1.9 integral.
    for e in [6000,8000,10000]:
        q=2**e
        H=2**(19*e//10)
        lo=Q(e,2*10**30*q*q)
        hi=2*lo
        k=4//lo+1
        while k%6!=1: k+=1
        n=k+1
        assert 2*Q(1,k)<lo and hi<9*Q(1,k)
        assert Q(5*k-2,n**4)<=H*lo**3 and Q(3*k+7,n**5)<=H*lo**4
        assert Q(k*k+8*k-6,n**4)>H*hi**3
        # beta averaged over t and summed over j gives binom(N,4)/(8N)
        # in -l, since exp(beta)-1 >= beta.
        N=16*q
        loss=Q(comb(N,4),8*N)*Q(k,n**3)
        assert loss*2**(1045*e//1000)>100
        assert 5*q**3*hi**2*2**(980*e//1000)<1  # raw scale, before L
        log('scales','E1 e='+str(e),'old loss > 100 q^(-1.045), good-only deletion error 0')
        # In E2 the unthinned root may be bad. Thin to h nonzero
        # diagonal classes. Test the actual good-root hypothesis too.
        h=H
        assert h<k and Q(h*(k+1),k**4)<=H*lo**3
        s=Q(h*(k+2),k**5)
        assert s<=H*lo**4 and s>hi**4*h/9**4
        assert s>100*hi**4 and q**5*s*2**(1045*e//1000)<1
        assert q**5*hi**4*2**(2800*e//1000)<1
        log('scales','E2 e='+str(e),'thinned good root S > 100 p^4, test and rates pass')


def likelihood_examples():
    """Check change-of-measure algebra, using one rational discount
    factor per shared atom in place of the exponential.  The power
    counts below split between intermediate prescriptions and free hits
    exactly as in the proof. This finite test has no asymptotic claims.
    """
    V=range(7)
    null=-1
    N=6
    scale=2*len(V)
    missing=edges((0,3,4),(1,3,4),(2,3,4),(0,1,5),
                  (0,2,6),(1,4,5),(2,5,6),(3,4,6))
    def F(*xyz):
        return frozenset(xyz) in missing
    unit=Q(3,4)
    for mode in (0,1):
        def B(x,y):
            return mode and {x,y}=={1,6}
        U={5:0,6:1}
        cases=[({4:2},()),({4:2},((4,3),(4,6))),
               ({4:2},((5,3),(6,4))),({2:3,4:2},((3,6),(5,5))),
               ({},((2,2),(4,6)))]
        for extra,probes in cases:
            V0=U|extra
            # Only nonconflicting slot systems admit change of law.
            for t,z in list(V0.items())+list(probes):
                earlier=[v for s,v in V0.items() if s<t]
                assert all(z!=v and not B(z,v) for v in earlier)
                assert all(not F(z,v,w) for v,w in combinations(earlier,2))
            assert F(3,2,4)  # a probe at 4 would conflict after 3 and 2
            def forbidden(i,z,x,forced,tests):
                # The three explicit checks in B1 and the two in B2.
                if z==null: return False
                future=[v for t,v in forced.items() if t>i]
                def H(v):
                    return v==z or B(v,z) or any(F(v,z,a) for a in x)
                return (any(H(v) for v in future)
                        or any(F(z,v,w) for v,w in combinations(future,2))
                        or any(H(v) or any(F(v,z,w) for t,w in forced.items() if i<t<s)
                               for s,v in tests if i<s))
            def discounts(x,t,v,prescribed):
                return sum(F(v,a,z) and any(F(x[j-1],a,z)
                            for j in range(i+1,t) if j in prescribed)
                           for i in range(1,t) for a in x[:i-1] for z in V)
            cnt=accepted=paid=removed=stops=0
            masses=[Q(0),Q(0),Q(0)]
            def walk(x,W,original,old,new,old_surv,new_surv,logratio,testproduct,old_prefix,new_prefix):
                nonlocal cnt,accepted,paid,removed,stops
                i=len(x)+1
                # Includes the incoming transition at first failure.
                assert old==original*old_prefix
                assert new==original*new_prefix
                # A finite artificial stop, checked through the last
                # update. Count stopped prefixes exactly once. Full-path
                # likelihood statements are tested only on survivors.
                if sum(W)>=scale:
                    stops+=1
                    masses[0]+=old
                    masses[1]+=new
                    assert original>0 and old>0
                    return
                if i>N:
                    cnt+=1
                    masses[0]+=old
                    masses[1]+=new
                    # Probe positivity and actual assignments tested without
                    # using either set of future exclusions.
                    expected=all(x[t-1]==v for t,v in extra.items()) and bool(testproduct)
                    assert bool(new)==expected,(mode,x,V0,probes,new,testproduct)
                    if not expected:
                        removed+=1
                        return
                    accepted+=1
                    assert old*scale**len(extra)*testproduct==new*logratio
                    masses[2]+=old*scale**len(extra)*testproduct-new*logratio
                    def D(fixed):
                        return sum(discounts(x,t,v,fixed) for t,v in fixed.items())
                    def full(fixed):
                        return sum(discounts(x,t,v,range(1,t)) for t,v in fixed.items())
                    assert original*scale**len(U)==old*old_surv*unit**full(U)
                    if not probes:
                        assert original*scale**len(V0)==new*new_surv*unit**full(V0)
                        # exp(A_V-A_U+D^0_V-D^0_U-D_y^all)
                        Aold=old_surv*unit**D(U)
                        Anew=new_surv*unit**D(V0)
                        change=Anew/Aold*unit**(D(U)-D(V0)+full(extra))
                        assert old*scale**len(extra)==new*change
                        paid+=int(D(V0)>D(U))
                    return
                R=[unit**discounts(x,i,v,range(1,i)) for v in V]
                P={v:W[v]*R[v]/scale for v in V}
                P[null]=1-sum(P.values())
                assert P[null]>=0
                def H(v,z):
                    return z==v or B(v,z) or any(F(v,z,a) for a in x)
                keep=[1-sum(P[z] for z in V if H(v,z)) for v in V]
                assert min(keep)>0
                def mass(fixed,tests):
                    return sum(p for z,p in P.items() if not forbidden(i,z,x,fixed,tests))
                orem=mass(U,()) if i not in U else Q(1)
                nrem=mass(V0,probes) if i not in V0 else Q(1)
                for s,v in probes:
                    if s==i:
                        testproduct*=W[v]*R[v]
                        logratio*=R[v]
                for t,v in U.items():
                    if i<t: old_surv/=keep[v]
                for t,v in V0.items():
                    if i<t: new_surv/=keep[v]
                for t,v in list(extra.items())+list(probes):
                    if i<t: logratio/=keep[v]
                if i in extra: logratio*=R[extra[i]]
                logratio*=nrem/orem
                for z,p in P.items():
                    if not p: continue
                    if (z!=U[i] if i in U else forbidden(i,z,x,U,())): continue
                    no=old if i in U else old*p/orem
                    if i in V0:
                        nn=new*int(z==V0[i])
                    else:
                        nn=0 if forbidden(i,z,x,V0,probes) else new*p/nrem
                    nextW=[Q(0) if H(v,z) else W[v]/keep[v] for v in V]
                    walk(x+(z,),nextW,original*p,no,nn,old_surv*orem,new_surv*nrem,
                         logratio,testproduct,old_prefix/(p if i in U else orem),
                         new_prefix/(p if i in V0 else nrem) if nn else Q(0))
            walk((),[Q(1)]*len(V),*[Q(1)]*9)
            assert masses==[1,1,0] and accepted and stops
            if not probes: assert paid
            log('likelihood','B='+str(mode),'extra',extra,'probes',probes,
                'stopped prefixes',stops,'old',cnt,'supported',accepted,'removed',removed,'new payments',paid,
                'normalizations 1,1, ratio residual 0')

def main():
    comparison()
    indices()
    completeness()
    other_errors()
    class_examples()
    likelihood_examples()
    md='\n\n'.join('\n'.join(t) for t in tables)
    if sys.argv[1:]==['--tables']:
        print(md)
        return
    assert not sys.argv[1:]
    path=Path(__file__).resolve()
    source=path.with_name('UPGRADE_V2.md')
    def digest(b): return sha256(b).hexdigest()
    print('PASS symbolic integral and exact rational checks. Rates omit constants, logs and L.')
    print('Rates: sup/one-fixed/global. Costs t and extra are included. U,D give slack.')
    print('peel: lowercase=O(p), uppercase=unary, dot=end, /T(r,azst) or /S(r,azyst)=Section A test.')
    print('SHA256',path.name,digest(path.read_bytes()))
    if source.is_file():
        data=source.read_bytes()
        assert md in data.decode(), 'refresh embedded tables with --tables'
        print('PASS embedded tables match')
        print('SHA256',source.name,digest(data))
    print('SHA256 tables',digest(md.encode()))
    allrows=[]
    for group,items in sorted(records.items()):
        rows=sorted(items)
        payload='\n'.join(rows)
        allrows.extend(group+' '+s for s in rows)
        print('PASS',group,len(rows),'SHA256',digest(payload.encode()))
        for line in rows: print(' ',line)
    print('PASS total records',len(allrows),'SHA256',digest('\n'.join(allrows).encode()))
    print('Scope: finite patterns and inequalities only. No formal proof of completeness or asymptotics.')
if __name__=='__main__':
    main()
