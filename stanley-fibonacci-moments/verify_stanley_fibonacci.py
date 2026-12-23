"""Check the transfer formula against direct products using exact integers."""

from math import comb


def direct_moments(k, r, t, limit):
    fibonacci = [1] * k
    coefficients = {0: 1}
    moments = [1]
    for n in range(limit):
        if n:
            fibonacci.append(sum(fibonacci[-k:]))
        weight = fibonacci[-1]
        updated = coefficients.copy()
        for degree, coefficient in coefficients.items():
            shifted_degree = degree + weight
            updated[shifted_degree] = updated.get(shifted_degree, 0) + t * coefficient
        coefficients = updated
        moments.append(sum(coefficient**r for coefficient in coefficients.values()))
    return moments


def transfer_moments(k, r, t, limit):
    states = range(1, r)
    forced = [t ** ((k - 1) * (r - h)) for h in states]
    current = [comb(r, h) * t**h * forced[h - 1] for h in states]
    transition = [[0] * (r - 1) for h in states]
    for h in states:
        for next_h in states:
            if next_h >= h:
                transition[h - 1][next_h - 1] += comb(r - h, next_h - h) * t ** (next_h - h)
            if next_h <= h:
                transition[h - 1][next_h - 1] += comb(h, next_h) * t ** (r - h + next_h)
            transition[h - 1][next_h - 1] *= forced[next_h - 1]

    block_counts = {1: 1 + t**r}
    for length in range(k + 1, limit + 1, k):
        block_counts[length] = sum(current[h - 1] * t ** (r - h) for h in states)
        current = [
            sum(current[h - 1] * transition[h - 1][next_h - 1] for h in states)
            for next_h in states
        ]

    moments = [1]
    for n in range(1, limit + 1):
        moments.append(sum(
            count * moments[n - length]
            for length, count in block_counts.items()
            if length <= n
        ))
    return moments


if __name__ == "__main__":
    checks = 0
    for k in range(2, 11):
        for r in range(2, 14):
            for t in (-2, -1, 0, 1, 2, 3):
                direct = direct_moments(k, r, t, limit=14)
                transfer = transfer_moments(k, r, t, limit=14)
                assert direct == transfer, (k, r, t, direct, transfer)
                checks += len(direct)
    print(f"Verified {checks:,} coefficients against direct products.")
