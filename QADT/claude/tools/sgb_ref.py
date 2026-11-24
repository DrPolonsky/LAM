"""Reference oracle (untrusted) for WP1: strong Groebner bases over Z[x1..xn], lex order x1 > x2 > ...

  basis(E)         strong Buchberger with cofactor tracking: every g in G carries cs with g = sum cs[i]*E[i]
  check_basis      the exit conditions the Agda development must prove (cofactors, S-condition, G-closedness)
  member(p, E)     (True, cs) with p = sum cs[i]*E[i]   or   (False, r), r the top-irreducible remainder
  lattice_member   independent decision procedure (integer linear algebra, no Groebner theory) for the case
                   where the first generators are monic and univariate, f_i(x_i): used for differential tests
  basis(E, audit=True) additionally asserts the three facts behind the termination measure of section 4.5

Polynomials are dicts {exponent tuple: non-zero int}. Not optimised. Run:  python3 sgb_ref.py   (needs sympy)
"""
from itertools import product
from math import gcd
import random


# ---------------------------------------------------------------- polynomial arithmetic
def add(f, g, k=1):
    """f + k*g"""
    h = dict(f)
    for m, c in g.items():
        v = h.get(m, 0) + k * c
        if v:
            h[m] = v
        else:
            h.pop(m, None)
    return h


def mul(f, g):
    h = {}
    for m1, c1 in f.items():
        for m2, c2 in g.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            v = h.get(m, 0) + c1 * c2
            if v:
                h[m] = v
            else:
                h.pop(m, None)
    return h


def term(c, m):
    return {m: c} if c else {}


def lm(f):
    return max(f)                      # tuple comparison = lex with x1 > x2 > ...


def lt(f):
    m = lm(f)
    return f[m], m


def mdiv(a, b):
    """a | b on monomials"""
    return all(x <= y for x, y in zip(a, b))


def tdiv(s, t):
    """strong divisibility of terms: (c, m) | (d, m')"""
    return mdiv(s[1], t[1]) and t[0] % s[0] == 0


def msub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def mlcm(a, b):
    return tuple(max(x, y) for x, y in zip(a, b))


def egcd(a, b):
    """(d, u, v) with d = gcd(a, b) > 0 and d = u*a + v*b"""
    x0, y0, x1, y1 = 1, 0, 0, 1
    while b:
        q = a // b
        a, b, x0, y0, x1, y1 = b, a - q * b, x1, y1, x0 - q * x1, y0 - q * y1
    return (a, x0, y0) if a > 0 else (-a, -x0, -y0)


def comb(cs, E):
    h = {}
    for c, e in zip(cs, E):
        h = add(h, mul(c, e))
    return h


# ---------------------------------------------------------------- strong reduction, S- and G-polynomials
def top_reduce(f, cf, G):
    """Strong top-reduction of f modulo G = [(g, cg)]; the cofactor vector cf follows along."""
    while f:
        c, m = lt(f)
        for g, cg in G:
            d, n = lt(g)
            if tdiv((d, n), (c, m)):
                t = term(c // d, msub(m, n))
                f = add(f, mul(t, g), -1)
                cf = [add(a, mul(t, b), -1) for a, b in zip(cf, cg)]
                break
        else:
            break
    return f, cf


def pair_data(f, g):
    (a, m), (b, n) = lt(f), lt(g)
    return a, m, b, n, mlcm(m, n)


def spoly(F, H):
    """(b/d) (t/m) f - (a/d) (t/n) g   with d = gcd(a, b), t = lcm(m, n)"""
    (f, cf), (g, cg) = F, H
    a, m, b, n, t = pair_data(f, g)
    d = gcd(a, b)
    s, r = term(b // d, msub(t, m)), term(a // d, msub(t, n))
    return add(mul(s, f), mul(r, g), -1), [add(mul(s, x), mul(r, y), -1) for x, y in zip(cf, cg)]


def gpoly(F, H):
    """u (t/m) f + v (t/n) g   with d = u a + v b;  leading term d * t"""
    (f, cf), (g, cg) = F, H
    a, m, b, n, t = pair_data(f, g)
    d, u, v = egcd(a, b)
    s, r = term(u, msub(t, m)), term(v, msub(t, n))
    return add(mul(s, f), mul(r, g)), [add(mul(s, x), mul(r, y)) for x, y in zip(cf, cg)]


def strongly_divisible(t, G):
    return any(tdiv(lt(g), t) for g, _ in G)


def g_closed(G):
    """for every pair, the leading term gcd(a,b) * lcm(m,n) of its G-polynomial is strongly divisible"""
    for i in range(len(G)):
        for j in range(i):
            a, m, b, n, t = pair_data(G[i][0], G[j][0])
            if not strongly_divisible((gcd(a, b), t), G):
                return False
    return True


# ---------------------------------------------------------------- strong Buchberger
class Budget(Exception):
    pass


def basis(E, audit=False, pick=None, limit=None, stats=None):
    n = len(E)
    nv = len(next(iter(next(e for e in E if e))))
    unit = lambda i: [({(0,) * nv: 1} if i == j else {}) for j in range(n)]
    G, todo, trace = [], [], []

    def insert(h, ch):
        """Add h, then those G-polynomials (h, g), g old, whose leading term is not yet strongly divisible.
        One pass over the old elements keeps G G-closed (section 4.4)."""
        old = len(G)
        G.append((h, ch))
        for k in range(old):
            a, m, b, nn, t = pair_data(h, G[k][0])
            if not strongly_divisible((gcd(a, b), t), G):
                G.append(gpoly(G[old], G[k]))
        for i in range(old, len(G)):
            todo.extend((i, j) for j in range(i))
        if limit and len(G) > limit:
            raise Budget

    for i, e in enumerate(E):
        if e:
            insert(dict(e), unit(i))
    while todo:
        if pick:
            i, j = todo.pop(pick(len(todo)))
        else:                                     # smallest lcm first
            todo.sort(key=lambda ij: mlcm(lm(G[ij[0]][0]), lm(G[ij[1]][0])), reverse=True)
            i, j = todo.pop()
        r, cr = top_reduce(*spoly(G[i], G[j]), G)
        if r:                                     # an "S-addition"
            c, m = lt(r)
            d = 0
            for g, _ in G:
                a, mm = lt(g)
                if mdiv(mm, m):
                    d = gcd(d, a)
            if audit:
                assert g_closed(G), "(a) G must be G-closed before an S-addition"
                assert d == 0 or c % d, "(b) the term ideal of leading terms must grow"
            trace.append((m, gcd(d, c)))
            insert(r, cr)
    if audit:
        for j in range(len(trace)):
            for i in range(j):
                (mi, ei), (mj, ej) = trace[i], trace[j]
                if mdiv(mi, mj):
                    assert ei % ej == 0 and ej < ei, "(c) labels must drop to a proper divisor"
    if stats is not None:
        stats.update(size=len(G), s_additions=len(trace))
    return G


def check_basis(G, E):
    assert all(g == comb(cg, E) for g, cg in G), "cofactors"
    for i in range(len(G)):
        for j in range(i):
            assert not top_reduce(*spoly(G[i], G[j]), G)[0], "S-polynomial does not reduce to 0"
    assert g_closed(G), "not G-closed"
    return True


def member(p, E, G=None):
    G = basis(E) if G is None else G
    r, cr = top_reduce(dict(p), [{} for _ in E], G)        # cr = -(cofactors of p - r)
    if r:
        return False, r
    cs = [add({}, c, -1) for c in cr]
    assert comb(cs, E) == p
    return True, cs


# ---------------------------------------------------------------- independent check for number rings
def lattice_member(p, monic, gens):
    """Decide p in (monic + gens) when monic[i] is monic and univariate in x_i, by integer row reduction
    in the free Z-module Z[X]/(monic)."""
    nv = len(monic)
    degs = [lm(f)[i] for i, f in enumerate(monic)]

    def red(f):
        f = dict(f)
        while True:
            hit = next(((m, i) for m in f for i in range(nv) if m[i] >= degs[i]), None)
            if hit is None:
                return f
            m, i = hit
            shift = tuple(e - (degs[i] if k == i else 0) for k, e in enumerate(m))
            f = add(f, mul(term(f[m], shift), monic[i]), -1)

    mons = list(product(*[range(d) for d in degs]))
    vec = lambda f: [red(f).get(m, 0) for m in mons]
    rows = [vec(mul(term(1, m), g)) for g in gens for m in mons]
    piv, r = [], 0
    for col in range(len(mons)):
        while True:
            nz = [i for i in range(r, len(rows)) if rows[i][col]]
            if len(nz) <= 1:
                break
            i0 = min(nz, key=lambda i: abs(rows[i][col]))
            for i in nz:
                if i != i0:
                    q = rows[i][col] // rows[i0][col]
                    rows[i] = [a - q * b for a, b in zip(rows[i], rows[i0])]
        nz = [i for i in range(r, len(rows)) if rows[i][col]]
        if nz:
            rows[r], rows[nz[0]] = rows[nz[0]], rows[r]
            piv.append((r, col))
            r += 1
    v = vec(p)
    for i, col in piv:
        if v[col] % rows[i][col]:
            return False
        q = v[col] // rows[i][col]
        v = [a - q * b for a, b in zip(v, rows[i])]
    return not any(v)


# ---------------------------------------------------------------- helpers and self-test
def P(expr, vs):
    """sympy expression -> dict polynomial in the variables vs (listed in lex priority order)"""
    from sympy import Poly
    return {m: int(c) for m, c in Poly(expr, *vs).terms() if c}


def show(f, names):
    if not f:
        return "0"
    out = []
    for m in sorted(f, reverse=True):
        mon = "*".join(f"{v}^{e}" if e > 1 else v for v, e in zip(names, m) if e)
        c = f[m]
        out.append((f"{c}*{mon}" if abs(c) != 1 else ("-" + mon if c < 0 else mon)) if mon else str(c))
    return " + ".join(out).replace("+ -", "- ")


def acceptance_cases():
    from sympy import symbols
    x, y = symbols("x y")
    return [  # (name, variables, E, [(p, expected membership)])
        ("Z[i], ideal (2+i)", (x,), [x**2 + 1, x + 2], [(5, True), (1 + 3*x, True), (3, False), (1, False)]),
        ("Z[i], (1+2i, 1-2i) = (1)", (x,), [x**2 + 1, 1 + 2*x, 1 - 2*x], [(1, True)]),
        ("Z[sqrt-5], P = (2, 1+sqrt-5)", (x,), [x**2 + 5, 2, x + 1],
         [(x - 1, True), (6, True), (3, False), (1, False)]),
        ("Z[sqrt-5], P^2 = (2)", (x,), [x**2 + 5, 4, 2*x + 2, x**2 + 2*x + 1], [(2, True), (x + 1, False)]),
        ("Z[sqrt-5], (3,1+s)(3,1-s) = (3)", (x,), [x**2 + 5, 9, 3 + 3*x, 3 - 3*x, 1 - x**2],
         [(3, True), (x + 1, False)]),
        ("Z[sqrt7], 8+3sqrt7 is a unit", (x,), [x**2 - 7, 8 + 3*x], [(1, True)]),
        ("Z[i,sqrt2], ideal (sqrt2)", (x, y), [x**2 + 1, y**2 - 2, y], [(2*x, True), (1 + x, False)]),
        ("regression: the X,Y system", (x, y), [2*x**3 + x**2 + 1, 3*x**2 + y**2],
         [(4*y**6 + 3*y**4 - 18*y**2 + 27, True), (18*x + 4*y**4 + 3*y**2 - 9, True), (x - 1, False)]),
    ]


if __name__ == "__main__":
    for name, vs, E, queries in acceptance_cases():
        Ed, names, st = [P(e, vs) for e in E], [str(v) for v in vs], {}
        G = basis(Ed, audit=True, stats=st)
        check_basis(G, Ed)
        print(f"\n{name}:  E = {[show(e, names) for e in Ed]}")
        print(f"  strong GB: {st['size']} elements ({st['s_additions']} S-additions), leading terms "
              f"{sorted({show(term(*lt(g)), names) for g, _ in G})}")
        for p, expected in queries:
            pd = P(p, vs)
            ok, w = member(pd, Ed, G)
            assert ok == expected, (name, p)
            print(f"  {show(pd, names):30s} " + (f"IN   cofactors {[show(c, names) for c in w]}" if ok
                                                 else f"OUT  remainder {show(w, names)}"))

    random.seed(20261123)
    rnd = lambda deg, h: {m: c for m in product(*[range(d) for d in deg]) if (c := random.randint(-h, h))}

    # 1. differential test against the lattice oracle on random number-ring instances
    n_q = n_in = 0
    for trial in range(400):
        if trial % 2:                                         # Z[x]/(f), f monic of degree 2 or 3
            d = random.choice([2, 3])
            f = {(d,): 1, **{(k,): c for k in range(d) if (c := random.randint(-4, 4))}}
            monic, deg = [f], (d,)
        else:                                                 # Z[x,y]/(x^2 + a, y^2 + b)
            a, b = random.randint(-5, 5), random.randint(-5, 5)
            monic, deg = [add({(2, 0): 1}, term(a, (0, 0))), add({(0, 2): 1}, term(b, (0, 0)))], (2, 2)
        gens = [g for g in (rnd(deg, 6) for _ in range(random.choice([1, 2, 3]))) if g]
        E = monic + gens
        G = basis(E, audit=True)
        check_basis(G, E)
        for _ in range(6):
            p = rnd(tuple(d + 1 for d in deg), 9)
            if random.random() < .5:                          # plant a member
                p = comb([rnd(deg, 2) for _ in E], E)
            got = member(p, E, G)[0]
            assert got == lattice_member(p, monic, gens), (E, p)
            n_q += 1
            n_in += got
    print(f"\ndifferential test vs lattice oracle: {n_q} queries agree ({n_in} members, {n_q - n_in} non-members)")

    # 2. audit of the termination measure on general (non-monic) instances, arbitrary pair selection
    done = skipped = adds = longest = 0
    for trial in range(300):
        nv = random.choice([1, 2, 2, 3])
        deg = {1: 4, 2: 3, 3: 2}[nv]
        mons = [m for m in product(range(deg + 1), repeat=nv) if sum(m) <= deg]
        rp = lambda: {m: random.choice([-6, -4, -3, -2, -1, 1, 2, 3, 4, 6, 9, 10])
                      for m in random.sample(mons, k=random.choice([1, 2, 3]))}
        E, st = [rp() for _ in range(random.choice([2, 2, 3]))], {}
        try:
            G = basis(E, audit=True, pick=random.randrange, limit=40, stats=st)
        except Budget:
            skipped += 1
            continue
        check_basis(G, E)
        assert all(member(comb([rp() for _ in E], E), E, G)[0] for _ in range(3))
        done, adds, longest = done + 1, adds + st["s_additions"], max(longest, st["s_additions"])
    print(f"termination audit: {done} random instances ({skipped} skipped on size budget), "
          f"{adds} S-additions, longest sequence {longest}: claims (a), (b), (c) held throughout")
