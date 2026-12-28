"""The entropy inequalities of Sections 3, 4 and 6 on random small laws, in floating point."""
import random
from collections import defaultdict
from itertools import product
from math import log

TOL = 1e-9
rng = random.Random(7)

def ent(pairs):
    """Conditional entropy of value given label, from triples (probability, value, label)."""
    joint, lab = defaultdict(float), defaultdict(float)
    for p, v, l in pairs:
        joint[v, l] += p
        lab[l] += p
    return sum(-p * log(p / lab[l]) for (v, l), p in joint.items() if p > 0)

class Law:
    """Atoms (probability, x, y, label)."""
    def __init__(self, atoms):
        self.atoms = atoms

    def copies(self, n):
        for c in product(self.atoms, repeat=n):
            p = 1.0
            for a in c:
                p *= a[0]
            yield p, c

    def h(self, n, f):
        """h of f(copies), given all labels."""
        return ent((p, f(c), tuple(a[3] for a in c)) for p, c in self.copies(n))

def random_law(size, labels=1, span=3):
    w = [rng.random() + .05 for _ in range(size)]
    t = 2 * sum(w)
    atoms = []
    for x in w:
        a, b, l = rng.randint(0, span), rng.randint(0, span), rng.randrange(labels)
        for e in (1, -1):
            atoms.append((x / t, e * a, e * b, (l, e)))
    return Law(atoms)

X = lambda a: a[1]
Y = lambda a: a[2]

def quantities(P, letters):
    n = len(letters)
    J = P.h(1, lambda c: (X(c[0]), Y(c[0])))
    hY = P.h(1, lambda c: Y(c[0]))
    iota = sum(hY + P.h(1, lambda c: X(c[0]) + r * Y(c[0])) - J for r in letters) / n
    cc = 2 * P.h(2, lambda c: X(c[0]) + Y(c[1])) - J
    ee = P.h(2, lambda c: X(c[0]) + X(c[1])) + P.h(2, lambda c: Y(c[0]) + Y(c[1])) - J
    return J, iota, cc, ee

def split(letters, s, trials):
    for _ in range(trials):
        P = random_law(rng.choice([2, 3]), rng.choice([1, 2]))
        M = 2
        co = [1, rng.choice([-2, 1, 3, 5])]
        J, i0, c0, e0 = quantities(P, letters)
        T = lambda a: X(a) + s * Y(a)
        L = P.h(1, lambda c: T(c[0])) - J / 2
        comb = lambda f, c: sum(u * f(a) for u, a in zip(co, c))
        full = lambda c: (comb(X, c), comb(Y, c))
        def both(f, two=False):
            """f is a linear form of one pair (or of two pairs). Entropy for P_c and for P_*."""
            m = 2 * M if two else M
            A, B = [], []
            for p, c in P.copies(m):
                lab = tuple(a[3] for a in c)
                if two:
                    u, w = c[:M], c[M:]
                    vals = [f(a, b) for a, b in zip(u, w)]
                    cond = (full(u), full(w))
                else:
                    vals = [f(a) for a in c]
                    cond = full(c)
                A.append((p, sum(x * y for x, y in zip(co, vals)), lab))
                B.append((p, tuple(vals[1:]), (lab, cond)))
            return ent(A), ent(B)
        Jc = P.h(M, full)
        Js = M * J - Jc
        hy = both(Y)
        ic = is_ = 0
        for r in letters:
            z = both(lambda a: X(a) + r * Y(a))
            ic += (hy[0] + z[0] - Jc) / len(letters)
            is_ += (hy[1] + z[1] - Js) / len(letters)
        a = both(lambda a, b: X(a) + Y(b), True)
        b = both(lambda a, b: X(a) + X(b), True)
        c = both(lambda a, b: Y(a) + Y(b), True)
        assert ic + is_ <= M * i0 + TOL
        assert 2 * a[0] - Jc + 2 * a[1] - Js <= M * c0 + TOL
        assert b[0] + c[0] - Jc + b[1] + c[1] - Js <= M * e0 + TOL
        t = both(T)
        assert t[1] - Js / 2 >= (M - 1) * L - (Jc - J) / 2 - TOL
        assert t[0] - Jc / 2 >= L - (Jc - J) / 2 - TOL
        assert min(i0, c0, e0) >= -TOL
        assert c0 >= abs(P.h(1, lambda c: X(c[0])) - P.h(1, lambda c: Y(c[0]))) - TOL

def lists(letters, trials):
    n = len(letters)
    for _ in range(trials):
        P = random_law(3, 2)
        J, iota, cc, ee = quantities(P, letters)
        left = P.h(n, lambda c: sum(r * Y(a) for r, a in zip(letters, c)))
        right = P.h(n, lambda c: sum(X(a) for a in c)) + n * iota
        assert left <= right + TOL
        assert P.h(2, lambda c: Y(c[0]) + Y(c[1])) - P.h(1, lambda c: Y(c[0])) <= ee + TOL

def output(trials):
    for _ in range(trials):
        P = random_law(3, 1)
        p, q = rng.choice([1, 2, 3, -5]), rng.choice([1, 2, -3, 7])
        J, _, cc, _ = quantities(P, [1])
        T = P.h(1, lambda c: q * X(c[0]) + p * Y(c[0]))
        d = P.h(2, lambda c: p * Y(c[0]) - q * Y(c[1])) - P.h(1, lambda c: Y(c[0]))
        assert T - J / 2 <= cc / 2 + d + TOL
        # masking: a row with two terms that may share one input, two noise copies per term
        w = [rng.choice([1, 2, 3]), rng.choice([1, 2, 3])]
        e = [rng.choice([1, -1]) for _ in w]
        same = rng.random() < .5
        row = lambda c: e[0] * w[0] * Y(c[0]) + e[1] * w[1] * Y(c[0] if same else c[1])
        noise = lambda c: w[0] * (Y(c[0]) + Y(c[1])) + w[1] * (Y(c[2]) + Y(c[3]))
        Z = random_law(2, 1)
        g = lambda i: Z.h(i, lambda c: sum(Y(a) for a in c))
        assert Z.h(2, row) <= Z.h(4, noise) + 2 * (g(3) - g(2)) + TOL
        assert g(3) - g(2) <= g(2) - g(1) + TOL

def chain(trials):
    """v = 2, p = f0 f1, q = g0 g1, with the 4 by 4 matrices of Lemma 8."""
    for _ in range(trials):
        f = [rng.choice([1, 2, 3]) for _ in range(2)]
        g = [rng.choice([1, 2, 3]) for _ in range(2)]
        P = random_law(1, 1) if rng.random() < .2 else Law([(.5 * w, 0, e * y, (0, e)) for e in (1, -1)
                                                          for w, y in ((.3, 1), (.7, rng.choice([0, 2, 3])))])
        # A maps e_(a,b) to f[a] e_(a+1,b), and B maps e_(a,b) to g[b] e_(a,b+1)
        def AU_BU(c):
            U, V = c[:4], c[4:]
            return tuple(f[1 - a] * Y(U[2 * (1 - a) + b]) - g[1 - b] * Y(V[2 * a + 1 - b])
                         for a in range(2) for b in range(2))
        left = P.h(2, lambda c: f[0] * f[1] * Y(c[0]) - g[0] * g[1] * Y(c[1])) - P.h(1, lambda c: Y(c[0]))
        right = (P.h(8, AU_BU) - 4 * P.h(1, lambda c: Y(c[0]))) / 4
        assert left <= 2 * right + TOL

def start(trials):
    """Section 6: conditioning on a second draw of X given Y."""
    for _ in range(trials):
        m = rng.randint(3, 7)
        pts = {(rng.randint(0, 3), rng.randint(0, 3)) for _ in range(m)}
        w = {z: rng.random() + .02 for z in pts}
        t = sum(w.values())
        w = {z: x / t for z, x in w.items()}
        letters, s = [1, 2], rng.choice([3, -1, 5])
        H = lambda f: ent((p, f(*z), 0) for z, p in w.items())
        N = max([H(lambda x, y: x), H(lambda x, y: y)] + [H(lambda x, y: x + r * y) for r in letters])
        HT = H(lambda x, y: x + s * y)
        d = 2 * N - HT
        py = defaultdict(float)
        for (x, y), p in w.items():
            py[y] += p
        # triples (x, y, label) with label a second draw of x given y
        tri = defaultdict(float)
        for (x, y), p in w.items():
            for (x2, y2), p2 in w.items():
                if y2 == y:
                    tri[x, y, x2] += p * p2 / py[y]
        lab = defaultdict(float)
        for (x, y, l), p in tri.items():
            lab[l] += p
        one = lambda f: ent((p, f(x, y), l) for (x, y, l), p in tri.items())
        two = lambda f: ent((p * p2 / lab[l], f(x, y, a, b), l) for (x, y, l), p in tri.items()
                            for (a, b, m2), p2 in tri.items() if m2 == l)
        J = one(lambda x, y: (x, y))
        iota = sum(one(lambda x, y: y) + one(lambda x, y: x + r * y) - J for r in letters) / 2
        assert iota <= d + TOL
        assert J >= 2 * N - 2 * d - TOL and one(lambda x, y: x + s * y) - J / 2 >= N - 2 * d - TOL
        assert two(lambda x, y, a, b: y - b) <= N + 2 * d + TOL
        assert two(lambda x, y, a, b: x + b) <= N + 4 * d + TOL
        assert two(lambda x, y, a, b: x - a) <= N + 9 * d + TOL
        assert two(lambda x, y, a, b: y + b) <= N + 8 * d + TOL
        assert two(lambda x, y, a, b: x + a) <= N + 29 * d + TOL
        assert two(lambda x, y, a, b: x - b) <= N + 14 * d + TOL

split([1, 2], 3, 60)
split([1, 2, -3], -1, 40)
lists([1, 2], 100)
lists([1, 3, -2], 60)
output(80)
chain(25)
start(3000)
print("entropy: splitting, lists, masking, matrices and conditioning hold on all random laws")
