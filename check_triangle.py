"""Check triangle certificates from Hexagon 2611.00511v1 by integer arithmetic."""

from fractions import Fraction as Q
from itertools import combinations_with_replacement


def triples(total):
    for i in range(total + 1):
        for j in range(total - i + 1):
            yield i, j, total - i - j


def triangle(n, w):
    """Return k and the three probability numerators for p = w / sum(w)."""
    d = sum(w)
    if n < 2 or d <= 0 or len(w) != 3 or min(w) < 0:
        raise ValueError((n, w))
    left = n - 1
    k = []
    for weight in w:
        cap = n*n * weight // ((n - 1) * d)
        take = min(cap, left)
        k.append(take)
        left -= take
    b = [n*n * weight - (n - 1)*d * count for weight, count in zip(w, k)]
    if left or min(b) < 0 or sum(b) != (2*n - 1)*d:
        raise ArithmeticError(("capacity or weights", n, w))
    return k, b


def check(n, w):
    d = sum(w)
    k, b = triangle(n, w)
    # Row h is n*d times the displacement of triangle vertex h from p.
    offsets = []
    for h in range(3):
        counts = [k[i] + (i == h) for i in range(3)]
        if b[h] and any(x and not wi for x, wi in zip(counts, w)):
            raise ArithmeticError(("zero-weight label selected", n, w))
        offsets.append([d*x - n*wi for x, wi in zip(counts, w)])

    # Multiply the covariance identity by (2n-1)*n^2*d^3.
    for i, j in combinations_with_replacement(range(3), 2):
        observed = sum(b[h]*offsets[h][i]*offsets[h][j] for h in range(3))
        covariance = (i == j)*d*w[i] - w[i]*w[j]
        remainder = (i == j)*(n - 1)*k[i] - k[i]*k[j]
        if observed != n*n*d*covariance - d**3*remainder:
            raise ArithmeticError(("second moment", n, w, i, j))


def extremal_ratio(n):
    # The data are 2n-1 zeros and one unit point on a line.
    theta = Q(1, 2*n)
    variance = theta * (1 - theta)
    loss = min((1 - theta)*Q(j, n)**2 + theta*(1 - Q(j, n))**2
               for j in range(n + 1))
    ratio = loss / variance
    if ratio != Q(2*n, 2*n - 1):
        raise ArithmeticError(("extremal example", n))
    return ratio


def main():
    tested = 0
    for n in range(2, 17):
        for d in range(1, 14):
            for w in triples(d):
                check(n, w)
                tested += 1
        print(f"n = {n:2d}   extremal ratio = {extremal_ratio(n)}")
    print(f"Checked {tested} triangle certificates.")


if __name__ == "__main__":
    main()
