"""Lemma 8: commuting matrices A, B with A^v = p, B^v = q and short rows. Exact arithmetic."""
import random
from itertools import product
from math import prod

def factor(v):
    out, p = [], 2
    while v > 1:
        if v % p == 0:
            q = 1
            while v % p == 0:
                v //= p
                q *= p
            out.append((p, q))
        p += 1
    return out

def matmul(A, B):
    """Product of matrices, using that the rows are sparse."""
    n = len(B[0])
    short = [[(j, x) for j, x in enumerate(r) if x] for r in B]
    out = []
    for r in A:
        s = [0] * n
        for i, x in enumerate(r):
            if x:
                for j, y in short[i]:
                    s[j] += x * y
        out.append(s)
    return out

def kron(A, B):
    return [[a * b for a in r for b in s] for r in A for s in B]

def zeta_power(v, l):
    """Matrix of multiplication by zeta_v^l in the product of the power bases."""
    M = [[1]]
    for p, q in factor(v):
        step = q // p
        phi = q - step
        # zeta_v = product of zeta_q^c with c * (v/q) = 1 mod q
        c = pow(v // q, -1, q)
        N = [[0] * phi for _ in range(phi)]
        for j in range(phi):
            e = (j + c * l) % q
            if e < phi:
                N[e][j] = 1
            else:
                for i in range(p - 1):
                    N[i * step + e - phi][j] = -1
        M = kron(M, N)
    return M

def build(terms, v, offset, total):
    """terms: list of lists of v integers. Acts on the coordinates offset.. of (Z/v)^total."""
    phi = len(zeta_power(v, 0))
    Z = list(product(range(v), repeat=total))
    index = {z: i for i, z in enumerate(Z)}
    size = len(Z) * phi
    A = [[0] * size for _ in range(size)]
    unit = [0] * size
    pw = [zeta_power(v, l) for l in range(v)]
    assert all(x in (0, 1, -1) for M in pw for r in M for x in r)
    for z in Z:
        for a, f in enumerate(terms):
            i = offset + a
            w = list(z)
            w[i] = (w[i] + 1) % v
            M = pw[sum(z[offset:i]) % v]
            row, col = index[tuple(w)] * phi, index[z] * phi
            for x in range(phi):
                for y in range(phi):
                    if M[x][y]:
                        A[row + x][col + y] += f[z[i]] * M[x][y]
                        unit[row + x] += 1
    return A, max(unit)

def main():
    rng = random.Random(1)
    done = []
    for v, n, m in [(1, 3, 2), (2, 1, 1), (2, 2, 2), (2, 3, 2), (3, 1, 1), (3, 2, 1), (3, 2, 2), (4, 1, 1),
                    (4, 2, 1), (5, 1, 1), (5, 2, 1), (6, 1, 1), (6, 2, 1), (8, 1, 1), (9, 1, 1), (12, 1, 1)]:
        P = [[rng.randint(-5, 5) for _ in range(v)] for _ in range(n)]
        R = [[rng.randint(-5, 5) for _ in range(v)] for _ in range(m)]
        value = lambda T: sum(prod(f) for f in T)
        A, ua = build(P, v, 0, n + m)
        B, ub = build(R, v, n, n + m)
        assert ua <= v * n and ub <= v * m
        assert matmul(A, B) == matmul(B, A)
        for M, T in ((A, P), (B, R)):
            X = M
            for _ in range(v - 1):
                X = matmul(X, M)
            c = value(T)
            assert all(X[i][j] == (c if i == j else 0) for i in range(len(X)) for j in range(len(X)))
        done.append((v, n, m, len(A)))
    print("roots: A^v = p, B^v = q, AB = BA for (v, terms of p, terms of q, size) =")
    print("  " + ", ".join(map(str, done)))
    for v in range(1, 61):
        M = zeta_power(v, 1)
        assert all(x in (0, 1, -1) for l in range(v) for r in zeta_power(v, l) for x in r)
        if len(M) <= 12:
            X, order = M, 1
            one = zeta_power(v, 0)
            while X != one:
                X, order = matmul(X, M), order + 1
            assert order == v
    print("roots: powers of zeta_v have entries 0, 1, -1 for v <= 60")

main()
