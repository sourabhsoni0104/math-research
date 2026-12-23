"""Construct a compressed chromatic witness for an admissible irreducible
monic polynomial of degree >= 2. Coefficients are CONSTANT FIRST.
Preconditions are not tested. No resource bound is implied.
Example: python3 construct.py 1 0 0 0 1 > examples/eighth.json
"""
from fractions import Fraction as Q
from itertools import count
from math import lcm
import sys, json


def solve(cols, rhs):
    """Rational square system, column representation."""
    rows = [list(r) + [v] for r, v in zip(zip(*cols), rhs)]
    for i in range(len(rows)):
        j = next(j for j in range(i,len(rows)) if rows[j][i])
        rows[i],rows[j] = rows[j],rows[i]
        rows[i] = [a/rows[i][i] for a in rows[i]]
        for j,r in enumerate(rows):
            if j != i and r[i]:
                rows[j] = [a-r[i]*b for a,b in zip(r,rows[i])]
    return tuple(r[-1] for r in rows)


def positive_relation(cols):
    """Find x >= 0 with cols*x = (-1,...,-1), using phase I and Bland's rule."""
    d, n = len(cols[0]), len(cols)
    basis = list(range(n,n+d))
    rows = [[-v[i] for v in cols]+[Q(i==j) for j in range(d)]+[Q(1)] for i in range(d)]
    while True:
        artificial = [i for i,b in enumerate(basis) if b>=n]
        if not any(rows[i][-1] for i in artificial):
            return {b:rows[i][-1] for i,b in enumerate(basis) if rows[i][-1]}
        enter = next((j for j in range(n+d)
                      if sum(rows[i][j] for i in artificial) > int(j>=n)),None)
        if enter is None:
            return None
        _,_,k = min((r[-1]/r[enter],basis[i],i) for i,r in enumerate(rows) if r[enter]>0)
        rows[k] = [a/rows[k][enter] for a in rows[k]]
        for i,r in enumerate(rows):
            if i != k and r[enter]:
                rows[i] = [a-r[enter]*b for a,b in zip(r,rows[k])]
        basis[k] = enter


class Field:
    def __init__(self, f):
        self.d = len(f)-1
        self.f = f
        self.units = [tuple(Q(i==j) for i in range(self.d)) for j in range(self.d)]
        self.one,self.x = self.units[:2]

    def add(self,*args):
        return tuple(map(sum,zip(*args)))

    def shift(self,a,k):
        return (a[0]+k,)+a[1:]

    def mul(self,a,b):
        t = [Q(0)]*(2*self.d-1)
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    t[i+j]+=x*y
        for i in range(self.d-2,-1,-1):
            c=t.pop()
            for j,f in enumerate(self.f[:-1]):
                t[i+j]-=c*f
        return tuple(t)

    def power(self,a,n):
        b=self.one
        while n:
            if n%2: b=self.mul(a,b)
            n//=2
            if n: a=self.mul(a,a)
        return b

    def ratio(self,desc):
        # (shift, path length, parallel copies, diamond steps)
        s,length,copies,steps=desc
        z=self.shift(self.x,-s)
        a,b=self.shift(self.one,-1),self.one  # single-edge weights
        for _ in range(length-1):
            a,b=self.mul(self.shift(z,-1),b),self.add(a,self.mul(self.shift(z,-2),b))
        a,b=self.power(a,copies),self.power(b,copies)
        for _ in range(steps):
            a2,b2=self.mul(a,a),self.mul(b,b)
            a,b=(self.add(self.mul(a2,a2),self.mul(self.shift(z,-1),self.mul(b2,b2))),
                 self.mul(b2,self.add(a2,a2,self.mul(self.shift(z,-2),b2))))
        if not any(a) or not any(b):
            return 'same' if not any(a) else 'different'
        return solve([self.mul(u,b) for u in self.units],a)


def construct(f):
    if len(f)<3 or f[-1]!=1:
        raise ValueError('Need a monic polynomial of degree >= 2')
    K=Field(f)
    base=(0,2,1,0)
    g=K.ratio(base)
    words=[((base,i),) for i in range(1,K.d+1)]
    vectors=[K.shift(K.power(g,i),-1) for i in range(1,K.d+1)]
    seen=set(words)
    basis=vectors[:]
    ratios={base:g}

    def insert(word):
        word=tuple((k,p) for k,p in word if p)
        if word in seen: return
        seen.add(word)
        v=K.one
        for key,p in word:
            v=K.mul(v,K.power(ratios[key],p))
        words.append(word)
        vectors.append(K.shift(v,-1))

    def attempt():
        order=sorted(range(len(words)),key=lambda i:
                     max(abs(x.numerator).bit_length()+x.denominator.bit_length() for x in vectors[i]))
        rel=positive_relation([solve(basis,vectors[i]) for i in order])
        if rel: rel={order[i]:x for i,x in rel.items()}
        if rel is None: return
        S=max([0]+[key[0] for i in rel for key,_ in words[i]])
        goal=solve(basis,K.shift(tuple(-x for x in K.x),S))
        if not all(x.denominator==1 for x in goal): raise ArithmeticError('basis failure')
        den=lcm(*(x.denominator for x in rel.values()))
        scale=den*max(0,(-min(map(int,goal))+den-1)//den)
        coeff={i:int(x)+scale for i,x in enumerate(goal)}
        for i,x in rel.items(): coeff[i]=coeff.get(i,0)+int(scale*x)
        return dict(f=f,S=S,groups=[[v,words[i]] for i,v in sorted(coeff.items()) if v])

    # Increase all bounds fairly. The auxiliary factors break ties and flip signs.
    for n in count(1):
        new=[(s,k,1,0) for s in range(n+1) for k in range(2,5*n+5)]
        new += [(0,2,2*i+1,j) for i in range(n) for j in range(1,n.bit_length()+1)]
        for key in new:
            if key in ratios: continue
            r=K.ratio(key)
            if isinstance(r,str):
                return dict(f=f,zero=key,mode=r)
            ratios[key]=r
        paths=[key for key in ratios if key[3]==0 and key[2]==1]
        short=[k for k in paths if k[1]==2]
        for key in ratios:
            for p in range(1, min(6*n+1,1+32*n//(key[2]*4**key[3]))):
                insert([(key,p)])
        ans=attempt()
        if ans: return ans
        # All (u^a h)^p times an optional sign-changing factor are reached.
        if n>=3:
            for key in ratios:
                if key[1]*key[2]*4**key[3] > 2*n: continue
                for h in short:
                    for a in range(1,n-1):
                        for p in range(1,n-1):
                            for sign in [None]+short:
                                insert([(key,a*p),(h,p)]+([(sign,1)] if sign else []))
            ans=attempt()
            if ans: return ans

if __name__=='__main__':
    if hasattr(sys,"set_int_max_str_digits"): sys.set_int_max_str_digits(0)
    print(json.dumps(construct(list(map(int,sys.argv[1:])))))
