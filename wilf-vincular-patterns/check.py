"""Independent checks of the four literal patterns and the two stack rules."""
from collections import Counter
from itertools import combinations, permutations


def direct(n):
    """Record the relative ranks and all eligible adjacency positions."""
    counts = [0] * 4
    patterns = [("2143", 1), ("2413", 1), ("1423", 0), ("3214", 2)]
    sites = list(combinations(range(n), 4))
    for word in permutations(range(n)):
        seen = set()
        for positions in sites:
            values = tuple(word[i] for i in positions)
            ranks = sorted(values)
            order = "".join(str(1 + ranks.index(v)) for v in values)
            for i in range(3):
                if positions[i+1] == positions[i]+1:
                    seen.add((order, i))
        for i, pattern in enumerate(patterns):
            counts[i] += pattern not in seen
    return counts


def step(states, split):
    children = Counter()
    for stack, weight in states.items():
        for i, entry in enumerate(stack):
            k = len(stack) - 1 - i
            for b in range(entry + 1):
                push = stack[-1] + 1 if split and k else b + k
                children[stack[:i] + (entry - b, push)] += weight
    return children


if __name__ == "__main__":
    left = right = Counter({(0,): 1})
    print(" n      rule A      rule B   2-14-3  2-41-3  14-2-3  3-2-14")
    for n in range(16):
        if n:
            left = step(left, False)
            right = step(right, True)
        a, b = sum(left.values()), sum(right.values())
        counts = direct(n) if n <= 8 else []
        print(f"{n:2} {a:11} {b:11} " + "".join(f"{v:8}" for v in counts))
        if a != b or any(x != a for x in counts):
            raise ValueError(f"disagreement at length {n}")
