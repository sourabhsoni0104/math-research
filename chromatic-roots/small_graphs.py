"""Verify two explicit graphs by computing chromatic polynomials from edges.
No two-terminal formula, field arithmetic, or external libraries are used.
"""
from functools import cache
from itertools import combinations


def edge(a,b):
    return (min(a,b),max(a,b))


def identify(V,E,a,b):
    assert edge(a,b) not in E
    return chromatic(V-{b},frozenset(edge(a if u==b else u,a if v==b else v)
                                      for u,v in E))


def plus(a,b):
    c=list(a)
    for i,x in enumerate(b):
        c[i]+=x
    return tuple(c)


@cache
def chromatic(V,E):
    if not V:
        return (1,)
    # A simplicial vertex has exactly q - degree extensions for each coloring.
    # Otherwise split on whether two nonadjacent neighbors have equal colors.
    for v in sorted(V, key=lambda w:sum(w in e for e in E)):
        neighbors={u for e in E if v in e for u in e if u!=v}
        missing=[edge(a,b) for a,b in combinations(neighbors,2) if edge(a,b) not in E]
        if not missing:
            f=chromatic(V-{v},frozenset(e for e in E if v not in e))
            return plus((0,)+f,tuple(-len(neighbors)*x for x in f))
        a,b=missing[0]
        return plus(chromatic(V,E|{(a,b)}),identify(V,E,a,b))
    raise ArithmeticError("missing vertex")


def check(n,edges,constant,linear):
    E=frozenset(edge(*e) for e in edges)
    f=list(chromatic(frozenset(range(n)),E))
    assert len(f)==n+1 and f[-1]==1
    for j in range(n,1,-1):
        f[j-2]-=constant*f[j]
        f[j-1]-=linear*f[j]
    if f[:2]!=[0,0]:
        raise ArithmeticError("nonzero quadratic remainder")
    print(f'PASS: {n} vertices, {len(E)} edges, factor X^2{linear:+}X{constant:+}')


if __name__=='__main__':
    # Vertices 0..4 form the palette. Vertex 5 is the free center.
    clique=list(combinations(range(5),2))
    spokes=[]
    for v in range(5):
        a=6+3*v
        spokes.extend([(v,a),(a,a+1),(a+1,a+2),(a+2,5)])
    check(21,clique+spokes,1,0)
    reserved=[(i,5) for i in range(4)]
    diamonds=[(i,j) for i in (4,8) for j in (6,7)]+[(i,j) for i in (8,5) for j in (9,10)]
    check(11,clique+reserved+diamonds,5,-5)
