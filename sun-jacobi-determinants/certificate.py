"""Construct the inverse on the nonconstant characters by polynomial Euclid."""
from pathlib import Path

n, p, modulus = 1822, 1823, 5469
c = pow(n, -1, modulus)
def strip(a):
    while a and not a[-1]:
        a.pop()
    return a

def inverse(f, q):
    a, b = [x % q for x in f], [q - 1] + [0]*(n - 1) + [1]
    u, v = [1], [0]
    strip(a)
    while a:
        if len(a) < len(b):
            a,b,u,v = b,a,v,u
        d = len(a)-len(b)
        r = a[-1] * pow(b[-1], -1, q) % q
        for j,x in enumerate(b):
            a[j+d] = (a[j+d] - r*x) % q
        u.extend([0]*max(0,len(v)+d-len(u)))
        for j,x in enumerate(v):
            u[j+d] = (u[j+d] - r*x) % q
        strip(a)
    assert len(b)==1
    w = [0]*n
    for j,x in enumerate(v):
        w[j%n] = (w[j%n]+x*pow(b[0],-1,q))%q
    return w

f = []
for i in range(n):
    t = pow(5,i,p)
    f.append((pow(t*t+5*t+5,911,p)+1)%p)
assert sum(f)==n and max(f)==2
a,b = inverse(f,3), inverse(f,p)
h = [(y+p*((x-y)*pow(p,-1,3)%3)-c*c)%modulus for x,y in zip(a,b)]
assert sum(h)%modulus==0
for k in range(n):
    assert (sum(x*h[k-i] for i,x in enumerate(f))+c)%modulus == int(k==0)

def pack(a,bits):
    return sum(x << (bits*i) for i,x in enumerate(a))

print('c, h(0), h(911), sum(h)', c,h[0],h[911],sum(h))
print('Complement determinant',pow(8,-1,modulus)*c*c*(h[0]+h[911])%modulus)
for name,x in [('table',pack(h,13)), ('pf',pack(f,36)),('ph',pack(h,36)),('prod',pack(f,36)*pack(h,36))]:
    Path('scratch/'+name).write_text(hex(x))
