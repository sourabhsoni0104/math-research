"""Check a compressed graph witness over Z[X]/f. No division or solver.
Usage: python3 verify.py [file.json ...]   (defaults to the included samples)
"""
from pathlib import Path
from math import comb
import sys, json


def require(condition):
    if not condition:
        raise ValueError("invalid certificate or nonzero polynomial remainder")


def check(cert):
    f=cert["f"]
    d=len(f)-1
    require(d>=2 and all(type(a) is int for a in f) and f[-1]==1)

    def linear(c=0,slope=0):
        return [c,slope]+[0]*(d-2)

    def add(*terms):
        return [sum(c) for c in zip(*terms)]

    def mul(*terms):
        result=linear(1)
        for a in terms:
            t=[0]*(2*d-1)
            for i,x in enumerate(result):
                for j,y in enumerate(a):
                    t[i+j]+=x*y
            for i in reversed(range(d-1)):
                for j in range(d):
                    t[i+j]-=f[j]*t[i+d]
            result=t[:d]
        return result

    def power(a,n):
        result=linear(1)
        for bit in bin(n)[2:]:
            result=mul(result,result)
            if bit=='1': result=mul(result,a)
        return result

    def evaluate(key):
        shift,length,count,depth=key
        require(all(type(u) is int for u in key))
        require(shift>=0 and length>=2 and count>0 and depth>=0)
        # For z=X-shift, B=((z-1)^length-(-1)^length)/z via binomial expansion.
        z=linear(-shift,1)
        B=linear()
        for i in range(length,0,-1):
            B=add(mul(z,B),linear(comb(length,i)*(-1)**(length-i)))
        A=add(B,linear((-1)**length))
        A,B=power(A,count),power(B,count)
        v=(length-1)*count
        for _ in range(depth):
            # Square in parallel, then series. Track the eigenvalues of
            # the color transition matrix, avoiding rational functions.
            A2,B2=mul(A,A),mul(B,B)
            dif=add(A2,mul(linear(-1),B2))
            B=mul(B2,add(dif,dif,mul(z,B2)))
            A=add(B,mul(dif,dif))
            v=4*v+1
        return A,B,v

    if 'zero' in cert:
        key=cert['zero']
        A,B,v=evaluate(key)
        require(cert['mode'] in ('same','different'))
        same=cert['mode']=='same'
        require(not any(A if same else B))
        return v+key[0]+2-int(same)

    S=cert['S']
    require(type(S) is int and S>=0)
    groups=cert['groups']
    require(len(groups)>0)
    size=1+S
    total=0
    All=linear(1)
    Special=linear()
    for count,word in groups:
        require(type(count) is int and count>0 and word)
        a=b=linear(1)
        size+=count
        total+=count
        for key,n in word:
            require(type(n) is int and n>0 and key[0]<=S)
            A,B,v=evaluate(key)
            a=mul(a,power(A,n))
            b=mul(b,power(B,n))
            size+=v*n*count
        # Retain one copy of each common B factor, removing b^(count-1).
        Special=add(mul(Special,b),mul(linear(count),a,All))
        All=mul(All,b)
    require(not any(add(mul(linear(-S-total,1),All),Special)))
    return size


if __name__=='__main__':
    if hasattr(sys,"set_int_max_str_digits"): sys.set_int_max_str_digits(0)
    paths=list(map(Path,sys.argv[1:])) or sorted(Path(__file__).with_name('examples').glob('*.json'))
    for path in paths:
        cert=json.loads(path.read_text())
        size=check(cert)
        print(f"{path.name}: PASS, f={cert['f']}, vertices={size}")
