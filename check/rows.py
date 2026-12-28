"""Section 2: the family of projective rows. Exact integer arithmetic."""
from fractions import Fraction as Q
from itertools import product
from math import gcd

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return c

def add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]

def power(a, n):
    c = [1]
    for _ in range(n):
        c = mul(c, a)
    return c

def trim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a

def polygcd_degree(a, b):
    a, b = [Q(x) for x in trim(a)], [Q(x) for x in trim(b)]
    while b:
        while len(a) >= len(b):
            f = a[-1] / b[-1]
            s = len(a) - len(b)
            for i, y in enumerate(b):
                a[i + s] -= f * y
            a.pop()
            a = trim(a)
            if not a:
                break
        a, b = b, a
    return len(a) - 1

def rows(k, D):
    """Coordinates of the output row G(t) as polynomials in t."""
    a, b = [0, 0, 1], [1, 1, 1]
    p = [[-(i + 1), 0, 1] for i in range(1, k + 1)]
    q = [[1, 1 + i + 1, 1] for i in range(1, k + 1)]
    W = power(a, D)
    for x in q:
        W = mul(W, power(x, D))
    V = [0]
    for i in range(k):
        s = power(p[i], D)
        for l in range(k):
            if l != i:
                s = mul(s, power(q[l], D))
        V = add(V, s)
    V = mul(power(b, D), V)
    A, C = ([0, 1], [1]), ([-1], [0, 1])
    f, g = mul(b, add(W, V)), mul(a, add(add(W, W), V))
    return [add(mul(f, A[i]), mul(g, C[i])) for i in (0, 1)]

def value(p, t):
    v = 0
    for c in reversed(p):
        v = v * t + c
    return v

def config(k, D, t):
    a, b = t * t, t * t + t + 1
    r = [Q(b * (t * t - i - 1), a * (b + (i + 1) * t)) for i in range(1, k + 1)]
    F = 1 + sum(x ** D for x in r)
    return r, 1 + 1 / F

def det(u, v):
    return u[0] * v[1] - u[1] * v[0]

def monomials(k, D):
    """Exponent vectors of total degree at most D."""
    if k == 0:
        yield ()
        return
    for e in range(D + 1):
        for m in monomials(k - 1, D - e):
            yield (e,) + m

def represented(r, s, d):
    """Is s = P(r)/Q(r) with degree <= d and coefficients at most 2^d? Brute force."""
    ms = [m for m in monomials(len(r), d)]
    vals = []
    for m in ms:
        v = Q(1)
        for x, e in zip(r, m):
            v *= x ** e
        vals.append(v)
    c = range(-2 ** d, 2 ** d + 1)
    values = {sum((x * y for x, y in zip(cs, vals)), Q(0)) for cs in product(c, repeat=len(ms))}
    return any(y != 0 and s * y in values for y in values)

def main():
    n = 0
    for k in range(1, 6):
        for D in range(1, 6):
            S = 2 * (k + 1) * D + 3
            U, Z = rows(k, D)
            assert polygcd_degree(U, Z) == 0
            for t in range(k + 3, k + 40):
                u, z = value(U, t), value(Z, t)
                assert z >= t ** S
                r, s = config(k, D, t)
                A, B, C = (t, 1), (t, t + 1), (-1, t)
                a, b = det(A, B), det(B, C)
                X = [(t + i + 1, t + 1) for i in range(1, k + 1)]
                assert [Q(b * det(A, x), a * det(x, C)) for x in X] == r
                # the output row is proportional to b*A + s*a*C
                assert det((b * A[0] + s * a * C[0], b * A[1] + s * a * C[1]), (u, z)) == 0
                assert all(0 < x < 1 for x in r) and all(x > y for x, y in zip(r, r[1:])) and s > 1
                n += 1
    print(f"rows: {n} members checked, no common factor for k, D <= 5")

    for k, D, t in [(1, 2, 4), (1, 2, 7), (1, 2, 20)]:
        r, s = config(k, D, t)
        assert represented(r, s, D) and not represented(r, s, D - 1)
    r, s = config(2, 1, 5)
    assert represented(r, s, 1)
    print("complexity: brute force agrees at k=1, D=2 (t = 4, 7, 20)")

    k = D = 1
    t, M = 10, 29
    U, Z = rows(k, D)
    u, z = value(U, t), value(Z, t)
    g = gcd(u, z)
    rowsin = [(t, 1), (t, t + 1), (-1, t), (t + 2, t + 1)]
    size = lambda w: len({w[0] * x + w[1] * y for x in range(M) for y in range(M)})
    counts = [size(w) for w in rowsin]
    out = size((u // g, z // g))
    assert out == M * M and max(counts) <= 3 * t * M
    r, s = config(k, D, t)
    print(f"example: r = {r[0]}, s = {s}, output row {(u // g, z // g)}, inputs {counts}, output {out}")

main()
