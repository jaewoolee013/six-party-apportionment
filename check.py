"""Exact local checks for the manuscript. Run with Python 3.9+.
This checks pointwise steps, signs, means and arithmetic. The passage to all
probability laws and party counts is in the accompanying proof and Lean files.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import ceil, floor

if not __debug__:
    raise SystemExit("Run without -O so assertions are active.")

v = (1, 1, 1, 399, 359, 39)
L = {0, 1, 2}
D, E, F = 3, 4, 5
S = L | {F}
rows = {D: (202, 410), E: (182, 409)}
pairs = list(map(set, combinations(sorted(L), 2)))
inputs = {}

def seats(x, group):
    return sum(x[i] for i in group)

def load(w, h):
    assert min(w) >= 0 and sum(w) == 800
    q = tuple(Q(h * a, sum(w)) for a in w)
    xs = [x for x in product(*(range(floor(b), ceil(b)+1) for b in q)) if sum(x) == h]
    assert xs and (w, h) not in inputs
    inputs[w, h] = len(xs)
    return q, xs

q, start = load(v, 400)
assert all(b - floor(b) == Q(1, 2) for b in q)
lhs = seats(q, L)
assert lhs == Q(3, 2)
missing = set()
for x in start:
    R = seats(x, S) >= 22
    assert R == (x[D]+x[E] <= 378)
    B = [(tuple(sorted(U)), j) for U in pairs for j in rows
         if seats(x, U | {j}) >= rows[j][0]]
    rhs = 1 + 2*R + len(B)
    assert seats(x, L) <= rhs
    if seats(x, L) == rhs:
        missing.update(B)
assert len(missing) == 6  # Deleting any triple breaks the pointwise cover.

q, nex = load(v, 401)
assert (q[D], q[E]) == (200-Q(1,800), 180-Q(41,800))
for x in nex:
    assert (seats(x, S) >= 22) == (x[D]+x[E] <= 379)
    assert int(seats(x, S) >= 22) <= 380-x[D]-x[E]
assert any(seats(x, S) >= 22 and x[D]+x[E] > 378 for x in nex)
base_bound = 380-q[D]-q[E]
assert base_bound == Q(42, 800)
rhs = 1 + 2*base_bound
print("Complement bound", base_bound)
for U in pairs:
    z, = L-U
    for j, (t, h) in rows.items():
        T = U | {j}
        assert len(T) == 3 and z not in T
        w = tuple(a + (i == j) - (i == z) for i, a in enumerate(v))
        assert all((b >= a if i in T else b <= a)
                   for i, (a,b) in enumerate(zip(v, w)))
        q, now = load(w, 400)
        assert q[j] == t-2
        assert all((seats(x,T) >= t) == (seats(x,U) >= 2) for x in now)
        q, later = load(w, h)
        if j == D:
            assert q[3:] == (205,184-Q(10,800),20-Q(10,800))
            def bound(x):
                return 409-x[D]-x[E]-x[F]
        else:
            assert q[3:] == (204-Q(9,800),184+Q(40,800),20-Q(49,800))
            def bound(x):
                return 224-x[D]-x[F]
        assert all(int(seats(x,U) >= 2) <= bound(x) for x in later)
        assert bound(q) == Q(20 if j == D else 58, 800)
        print("Pair", sorted(U), "recipient", "ABCDEF"[j], "bound", bound(q))
        rhs += bound(q)
assert len(inputs)==14 and sum(inputs.values())==113
assert rhs == Q(559,400) and lhs-rhs == Q(82,800)
assert (lhs-rhs)/14 == Q(41,5600)
print("Inputs",len(inputs),"quota allocations",sum(inputs.values()))
print("Required",lhs,"upper",rhs,"gap",lhs-rhs,"mean signed drop",(lhs-rhs)/14)
print("POINTWISE_CHECKS_PASSED")
