"""Exact local tests of roots.tex. Python 3.9+, no dependencies.
These tests do not build the enormous graphs in the classification theorem.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(ok):
    if not ok:
        raise ArithmeticError("identity failed")


def direct(adj, x):
    """Subset enumeration using closed neighborhoods as bit masks."""
    full = (1 << len(adj)) - 1
    total = 0
    for mask in range(1, full + 1):
        left, covered, weight = mask, 0, 1
        while left and covered != full:
            bit = left & -left
            covered |= adj[bit.bit_length()-1]
            left -= bit
            weight *= x
        if covered == full:
            total += weight * x**bin(left).count('1')
    return total


def cover(c, masks, r):
    """Formula (1), with each mask listing sites adjacent to one center."""
    return sum((-1)**bin(u).count('1') * r**sum(bool(u & h) for h in masks)
               for u in range(1 << c))


def core_test(x, t, pieces, pairs, pads):
    """Build actual small graphs, then compare direct counts with (1)-(2)."""
    y = x+1
    W = x**t + x*y**t
    r = F(x**t, W)
    n = sum(u+c for u,c,_ in pieces) + 2*pairs + pads
    adj = [(1 << n)-1 for _ in range(n)]
    correction, offset, stars = -2*x*pairs, 0, 0

    def edge(i, j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i

    def add_vertex():
        adj.append(1 << len(adj))
        return len(adj)-1

    for u, c, masks in pieces:
        sites = range(offset+u, offset+u+c)
        for i in range(offset, offset+u):
            for j in sites:
                adj[i] ^= 1 << j
                adj[j] ^= 1 << i
        for h in masks:
            center = add_vertex()
            stars += 1
            for _ in range(t):
                edge(center, add_vertex())
            for bit, site in enumerate(sites):
                if h >> bit & 1:
                    edge(center, site)
        correction += 1-y**c + (y**u-1)*(cover(c, masks, r)-1)
        offset += u+c
    for j in range(offset, offset+2*pairs, 2):
        adj[j] ^= 1 << (j+1)
        adj[j+1] ^= 1 << j
    check(direct(adj, x) == W**stars * (y**n - 1 + correction))


def pattern(c, K, radix, offset, digits):
    """Implement the pair reservations and singleton compensation on page 3."""
    full = (1 << c)-1
    masks, missed = [], [0]*c
    pairs = iter(combinations(range(c), 2))
    for j, d in enumerate(digits):
        for z in range(radix-1):
            i, k = next(pairs)
            count = K-j-int(z < d)
            masks.extend([full ^ (1 << i) ^ (1 << k)]*count)
            missed[i] += count
            missed[k] += count
    for i, count in enumerate(missed):
        masks.extend([full ^ (1 << i)]*((c-1)*K-count))
    masks.extend([full]*(c*c*K+offset-len(masks)))
    check(len(masks) == c*c*K+offset)
    return masks


def pair_tests():
    # Smaller digit alphabets suffice to check the local identity (4).
    count = 0
    for c, K, radix in [(3,3,2), (4,3,3), (5,2,6)]:
        for r, s in [(F(256,13),0), (F(6**9,6**9-5**10),3)]:
            ref = cover(c, pattern(c,K,radix,s,[0]*K), r)
            for digits in product(range(radix), repeat=K):
                change = cover(c, pattern(c,K,radix,s,digits), r)-ref
                want = (r-1)*r**((c*c-1)*K+s)*sum(d*r**i for i,d in enumerate(digits))
                check(change == want)
                count += 1
    return count


def arithmetic(m):
    q, t = m-1, 1
    while q**t >= m**(t-1):
        t += 1
    A = m**(t-1)
    B = A-q**t
    c = 10*q*A
    h = q*(c+1)+1
    K = 3*h
    M = (c*c-1)*K
    check(A >= m*B > 0 and comb(c,2) >= K*(A-1))
    # L can be huge. Compute the CRT solution p/L without expanding L.
    modulus = q**t
    Lmod = m*pow(A,M,modulus) % modulus
    multiplier = pow(2*m*Lmod, -1, modulus)
    check((2*m*Lmod*multiplier - 1) % modulus == 0)
    # Iterated lifting y^(m^j) = 1 mod m^(j+1) on small exponents.
    for j in range(12):
        check(pow(-q, m**j, m**(j+1)) == 1)
    for Z in [0,1,A-1,A,A+1,A**4-1,q**1000]:
        n, digits = Z, []
        while n:
            quotient, digit = divmod(n,A)
            digits.append(digit)
            check(0 <= quotient*B < n)
            n = quotient*B
        value = 0
        for d in reversed(digits):
            check(value % B == 0)
            value = d + A*(value//B)
        check(value == Z)


if __name__ == '__main__':
    count = 0
    for m in (4,6,8,10):
        for u in (1,2):
            for h in range(1,8):
                core_test(-m, 1, [(u,3,[h,5])],1,1)
                count += 1
        core_test(-m, 2, [(1,2,[1]), (2,2,[3])],1,1)
        core_test(-m, 5, [(2,3,[3])],1,1)
        count += 2
    # A complete batch at m=4, with two reference patterns and a change.
    core_test(-4,1,[(1,2,[3]),(1,2,[1]),(2,2,[1])],0,1)
    print(f'PASS: {count+1} direct graph evaluations')
    print(f'PASS: {pair_tests()} pair pattern comparisons')
    for m in range(4, 102, 2):
        arithmetic(m)
    print('PASS: parameter, modular and digit checks for even m from 4 to 100')
