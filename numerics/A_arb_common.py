"""Arb helpers for the direct similarity-exponent certificate."""
from flint import arb, fmpq

def q_of_delta(d):
    return (2 * d - 1) / (2 * (d - 1))

def hull(a, b):
    """Ball containing the two balls a, b (hence the real interval between)."""
    return arb(a).union(arb(b))


def exact(s):
    """Ball enclosing an exact decimal/rational given as a string 'p/q' or
    decimal 'x.yyy' (converted through fmpq, so the enclosure is of the exact
    rational number)."""
    if "/" in s:
        p, q = s.split("/")
        return arb(fmpq(int(p), int(q)))
    if "." in s:
        sign = -1 if s.startswith("-") else 1
        s2 = s.lstrip("+-")
        ip, fp = s2.split(".")
        num = int(ip + fp)
        den = 10 ** len(fp)
        return arb(fmpq(sign * num, den))
    return arb(int(s))

def fmt(x, n=20):
    return x.str(n, radius=True)
