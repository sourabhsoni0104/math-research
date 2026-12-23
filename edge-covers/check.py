"""Exact cross-checks for the edge-cover note. Python 3.10+, no dependencies."""
from itertools import combinations
from math import comb
from collections import Counter


def graph(n, edges):
    adj = [0]*n
    for i,j in edges:
        assert 0 <= i < n and 0 <= j < n and i != j and not adj[i] >> j & 1
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return tuple(adj)


def by_edges(n, edges):
    # State values count selections by their covered set and size.
    counts = Counter({(0, 0): 1})
    for i,j in edges:
        pair = (1 << i) | (1 << j)
        add = Counter()
        for (seen, k), c in counts.items():
            add[seen | pair, k+1] += c
        counts.update(add)
    return tuple(counts[(1 << n)-1, k] for k in range(len(edges)+1))


def by_vertices(adj):
    # Sum (-1)^(n-|T|) (1+x)^e(T) over induced subgraphs on T.
    n = len(adj)
    m = sum(row.bit_count() for row in adj)//2
    weights = [0]*(m+1)
    inside = [0]*(1 << n)
    for mask in range(1 << n):
        low = mask & -mask
        if low:
            rest = mask ^ low
            inside[mask] = inside[rest] + (adj[low.bit_length()-1] & rest).bit_count()
        weights[inside[mask]] += (-1)**(n-mask.bit_count())
    return tuple(sum(weights[j]*comb(j,k) for j in range(k,m+1)) for k in range(m+1))


def bouquet(a,b):
    m = a+b
    edges = []
    for cycle in (list(range(a)), [0]+list(range(a,m-1))):
        edges.extend(zip(cycle,cycle[1:]+cycle[:1]))
    return m-1, edges


def check_family():
    tests = 0
    for a in range(3,10):
        for b in range(a,19-a):
            n, edges = bouquet(a,b)
            m = a+b
            # I_(m-2) counts k nonconsecutive positions in a string of m-2.
            def term(k):
                return comb(m-1-k,k) if 0 <= 2*k <= m-1 else 0
            expected = tuple(term(k)+2*term(k-1) for k in range(m,-1,-1))
            assert by_edges(n,edges) == expected, (a,b)
            if m <= 12:
                assert by_vertices(graph(n,edges)) == expected
            if a == b == 3:
                assert expected == (0,0,0,6,11,6,1)
                print('Butterfly, ascending coefficients:', expected)
            tests += 1
    print('PASS: two cycles with 3 <= a <= b and a+b <= 18:',tests)


def complete(p,q):
    edges = [(i,j) for i in range(p) for j in range(p,p+q)]
    poly = by_vertices(graph(p+q,edges))
    if p+q <= 10:
        assert poly == by_edges(p+q,edges)
    if p == 2:
        assert poly == (0,)*q + (2**q-2,) + tuple(comb(q,k)*2**(q-k) for k in range(1,q+1))
    return poly


def connected(adj):
    seen = todo = 1
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = adj[bit.bit_length()-1] & ~seen
        seen |= new
        todo |= new
    return seen == (1 << len(adj))-1


def is_complete_bipartite(adj,p,q):
    a = adj[0]
    b = ((1 << len(adj))-1) ^ a
    return sorted((a.bit_count(),b.bit_count())) == [p,q] and all(
        neighbors == (b if a >> i & 1 else a) for i,neighbors in enumerate(adj))


def check_graphs():
    # Include every target K_pq of size <= 15 edges even when p+q > 6.
    targets = {complete(p,q):(p,q) for p in range(2,4) for q in range(p,15//p+1)}
    total = eligible = extremal = hits = exceptions = 0
    for n in range(3,7):
        possible = list(combinations(range(n),2))
        for m in range(n,len(possible)+1):
            for edges in combinations(possible,m):
                adj = graph(n,edges)
                degrees = [r.bit_count() for r in adj]
                if min(degrees) < 2:
                    continue
                total += 1
                poly = by_vertices(adj)
                if n <= 5:
                    assert poly == by_edges(n,edges)
                if poly in targets:
                    assert is_complete_bipartite(adj,*targets[poly])
                    hits += 1
                q = m//2
                if m != 2*q:
                    continue
                forbidden = (0,)*q + tuple(comb(q,k)*2**(q-k) for k in range(q+1))
                assert poly != forbidden
                if degrees.count(2)!=q or any(poly[:q]) or not poly[q] or not connected(adj):
                    continue
                eligible += 1
                exceptions += poly[q] == 7 and q == 3
                assert poly[q] <= 2**q-2 + (q == 3)
                if poly[q] == 2**q-2:
                    assert is_complete_bipartite(adj,2,q)
                    extremal += 1
    print('PASS: all labelled graphs of minimum degree >= 2 through order 6:',total)
    print('  complete bipartite polynomial matches:',hits)
    print('  graphs satisfying the counting lemma hypotheses:',eligible)
    print('  equality at 2^q-2:',extremal,'  exceptional counts of seven:',exceptions)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so assertions are enabled.')
    check_family()
    check_graphs()
