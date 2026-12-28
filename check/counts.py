"""Lemma 15: the word counts and the constant 24, checked in a range with exact integers
and with rational upper estimates for the roots."""
from fractions import Fraction as Q
from math import comb

def supply(k, D, m, J, e):
    """Words of length J in 1, m copies of -1 and -r_1,...,-r_k with product a fixed signed
    monomial of degree e, the variable letters in sorted order. The smaller of the two signs."""
    n = J - e
    return comb(J, e) * ((1 + m) ** n - abs(1 - m) ** n) // 2

def check(k, D):
    m = (k + 3) // 2
    J = 3 * D + 1
    L = 2 ** (D + 1) * comb(k + D, D)
    if D == 2 and k <= 2:
        n = {0: 130, 1: 300, 2: 300}
    else:
        n = {e: (7 if D > 2 else 8) * L for e in range(D + 1)}
    for e in range(D + 1):
        assert supply(k, D, m, J, e) >= 2 ** (D + 1) * n[e]
    assert supply(k, D, m, J, 0) >= 1 + max(n.values())
    gamma = sum(Q(2 ** (D + 1) * comb(k + e - 1, e), n[e]) for e in range(D + 1))
    # need 1/((1+1/(1+gamma))^(1/J) - 1) <= 8(k+1)D/(k+m)
    c = Q(8 * (k + 1) * D, k + m)
    assert (1 + 1 / c) ** J <= 1 + 1 / (1 + gamma)

n = 0
for k in range(1, 41):
    for D in range(2, 41):
        check(k, D)
        n += 1
print(f"counts: {n} pairs (k, D) with k <= 40, 2 <= D <= 40")
