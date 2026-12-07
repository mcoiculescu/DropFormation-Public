"""Direct Arb certification of the bracket for delta_0 from the manuscript consistency equation:

   I_3(delta)/I_4(delta) = (2 delta - 1)/(2 (delta - 1)),
   I_k(delta) = int_R f^{-k} dzeta,
   (f-1)^{1/2} (f + 2delta - 1)^{(2delta-1)/2} = |zeta|,  f >= 1,

Method:
 * I_k/2 = int_1^oo x^{-k} zeta'(x) dx, zeta'(x) = delta x (x-1)^{-1/2} (x+c)^{delta-3/2}
   (substitution zeta = zeta(x), x = f(zeta)).
 * [1, X]:  x = 1 + t^2,  integrand 2 delta (1+t^2)^{1-k} (1+c+t^2)^{delta-3/2},
   analytic; integrated by acb.integral (rigorous).
 * [X, oo): u = 1/x,  integrand delta u^{k-1-delta} g(u), g(u) = (1-u)^{-1/2}(1+cu)^{delta-3/2};
   g expanded in powers of u (exact Cauchy product of the two binomial series),
   integrated termwise, with the explicit remainder bound
     |sum_{n>=N} g_n U^{k-delta+n}/(k-delta+n)|
        <= U^{k-delta}/(k-delta+N) * rho^N [ (N+1)/(1-rho) + rho/(1-rho)^2 ],
   rho = c U < 1, valid for delta in [3/2, 5/2].
 * Literal check of the substitution: int_0^Z f^{-k} dzeta enclosed by monotone
   cell bounds with f computed implicitly by interval bisection.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flint import arb, acb, ctx, fmpq  # noqa: E402
from A_arb_common import exact, fmt, hull, q_of_delta  # noqa: E402

ctx.prec = 160


def check(cond, msg):
    print(("  OK   " if cond else "  FAIL ") + msg)
    if not cond:
        raise SystemExit("certification failed: " + msg)


def head(k, d, X):
    """int_1^X x^{-k} zeta'(x) dx via x = 1+t^2."""
    c = 2 * d - 1
    T = (X - 1).sqrt()
    ex = d - arb(3) / 2

    def f(t, analytic):
        return 2 * d * (1 + t * t) ** (1 - k) * (1 + c + t * t).pow(ex, analytic=analytic)
    v = acb.integral(f, 0, acb(T), rel_tol=arb(2) ** -120, abs_tol=arb(2) ** -120)
    assert v.imag.contains(0)
    return v.real


def tail(k, d, X, N=80):
    """int_X^oo x^{-k} zeta'(x) dx = delta int_0^U u^{k-1-delta} g(u) du, U = 1/X."""
    c = 2 * d - 1
    U = 1 / X
    rho = c * U
    alpha = d - arb(3) / 2
    check(alpha >= 0 and alpha <= 1, "alpha = delta - 3/2 in [0,1] (|binom(alpha,m)| <= 1)")
    check(c >= 1, "c >= 1 (so |g_n| <= (n+1) c^n)")
    check(rho < 1, "rho = c/X < 1")
    A = [arb(1)]
    B = [arb(1)]
    for j in range(N):
        A.append(A[-1] * (j + arb(1) / 2) / (j + 1))     # (1/2)_j / j!
        B.append(B[-1] * (alpha - j) / (j + 1) * c)        # binom(alpha, m) c^m
    s = arb(0)
    kd = k - d
    for n in range(N):
        gn = sum((A[j] * B[n - j] for j in range(n + 1)), arb(0))
        s += gn * U ** (kd + n) / (kd + n)
    rem = U ** kd / (kd + N) * rho ** N * ((N + 1) / (1 - rho) + rho / (1 - rho) ** 2)
    return d * (s + arb(0, rem.upper())), d * rem


def I_half(k, d, X=exact("20")):
    h = head(k, d, X)
    t, rem = tail(k, d, X)
    return h + t, rem


def Phi(d, verbose=False):
    """I_3/I_4 - (2d-1)/(2(d-1))."""
    I3, r3 = I_half(3, d)
    I4, r4 = I_half(4, d)
    if verbose:
        print("    I_3/2 =", fmt(I3, 30), " (tail remainder bound %s)" % fmt(r3.upper(), 3))
        print("    I_4/2 =", fmt(I4, 30), " (tail remainder bound %s)" % fmt(r4.upper(), 3))
    return I3 / I4 - q_of_delta(d)


# ----------------------------------------------------- literal implicit f check
def zeta(x, d):
    c = 2 * d - 1
    return (x - 1).sqrt() * (x + c) ** (c / 2)


def f_implicit(Z, d, lo=arb(1), hi=arb(100), iters=70):
    """Interval bisection: returns (lo, hi) with zeta(lo) <= Z <= zeta(hi) certified."""
    assert zeta(hi, d) > Z
    lo = arb(lo)
    hi = arb(hi)
    for _ in range(iters):
        mid = arb(((lo + hi) / 2).mid())
        zm = zeta(mid, d)
        if zm < Z:
            lo = mid
        elif zm > Z:
            hi = mid
        else:
            break   # undecided: keep the certified bracket
    return lo, hi


def literal_partial(k, d, Z, ncell):
    """Enclosure of int_0^Z f^{-k} dzeta from monotone cell bounds."""
    tot_lo = arb(0)
    tot_hi = arb(0)
    dz = Z / ncell
    brackets = []
    for i in range(ncell + 1):
        zi = Z * fmpq(i, ncell)
        if i == 0:
            brackets.append((arb(1), arb(1)))
        else:
            brackets.append(f_implicit(arb(zi), d, lo=brackets[-1][0]))
    for i in range(ncell):
        lo_i = brackets[i][0]          # f(zeta_i) >= lo_i
        hi_i1 = brackets[i + 1][1]     # f(zeta_{i+1}) <= hi_{i+1}
        # f^{-k} decreasing in zeta:  f(zeta_{i+1})^{-k} <= f^{-k} <= f(zeta_i)^{-k}
        tot_lo += dz * hi_i1 ** (-k)
        tot_hi += dz * lo_i ** (-k)
    return hull(tot_lo.lower(), tot_hi.upper()), brackets[-1]


if __name__ == "__main__":
    import flint
    print("python-flint", flint.__version__, " precision", ctx.prec, "bits")

    print("\nSign of Phi(delta) = I_3/I_4 - (2delta-1)/(2(delta-1)) at the published bracket endpoints")
    dlo, dhi = exact("2.1748717006384"), exact("2.1748717006661")
    plo = Phi(dlo, verbose=True)
    phi = Phi(dhi, verbose=True)
    print("  Phi(2.1748717006384) =", fmt(plo, 15))
    print("  Phi(2.1748717006661) =", fmt(phi, 15))
    check(plo < 0 and phi > 0, "sign change: delta_0 in (2.1748717006384, 2.1748717006661)")

    print("\nTight bracket around the hypergeometric value of delta_0")
    dhat = arb("2.17487170065204230711100510694886534709611049")
    for eps_s in ("1e-25", "1e-35"):
        eps = arb(eps_s)
        a, b = arb((dhat - eps).mid()), arb((dhat + eps).mid())
        pa, pb = Phi(a), Phi(b)
        print("  eps=%s: Phi(dhat-eps) = %s, Phi(dhat+eps) = %s" % (eps_s, fmt(pa, 8), fmt(pb, 8)))
        check(pa < 0 and pb > 0, "delta_0 in [dhat - %s, dhat + %s] (direct quadrature)" % (eps_s, eps_s))

    print("\nCross-check of I_3/I_4 against R(2)=4/3 at delta = 3/2")
    d32 = arb(3) / 2
    I3, _ = I_half(3, d32)
    I4, _ = I_half(4, d32)
    print("  I_3/I_4 at delta=3/2:", fmt(I3 / I4, 30))
    check((I3 / I4).contains(arb(fmpq(4, 3))), "I_3/I_4 = 4/3 at delta = 3/2")

    print("\nLiteral check of the substitution (implicit f, monotone cell bounds)")
    d = dhat
    Z = arb(4)
    for k in (3, 4):
        enc, (flo, fhi) = literal_partial(k, d, Z, 2000)
        Xz = hull(flo, fhi)
        # quadrature over [1, f(Z)] with f(Z) in [flo, fhi]: enclose by monotonicity in X
        q_lo = head(k, d, flo)
        q_hi = head(k, d, fhi)
        quad = hull(q_lo, q_hi)
        print("  k=%d: int_0^4 f^{-k} dzeta in %s (2000 zeta-cells);  int_1^{f(4)} x^{-k} zeta' dx in %s"
              % (k, fmt(enc, 8), fmt(quad, 12)))
        check(enc.overlaps(quad), "literal and substituted integrals agree (k=%d)" % k)
    print("\nAll checks passed.")
