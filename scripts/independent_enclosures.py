"""Independent, standard-library proof check of the cubic table.

The validated computation uses dyadic intervals, elementary recurrences for
all branch moments, and composite closed Newton-Cotes integration only in
the outer variable. The Airy root is bracketed by power series. This module
does not import the original scripts, Arb, or numerical quadrature libraries.
See notes/independent-enclosures.md for the analytic bounds.
"""

from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
import re


BITS = 448
UNIT = 1 << BITS
MOMENTS = 72
CELLS = 32
DEGREE = 20
LOG_TERMS = 280


def check(test, why):
    if not test:
        raise ArithmeticError(why)


def ceil_div(num, den):
    """Return ceil(num/den) with exact integers."""
    return -((-num) // den)


def floor_cbrt(x):
    """Bisection uses the monotonicity of cubing on nonnegative integers."""
    check(x >= 0, "negative cube root argument")
    lo, hi = 0, 1 << ((x.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 > x:
            hi = mid
        else:
            lo = mid
    check(lo**3 <= x < (lo + 1)**3, "cube root failure")
    return lo


class Box:
    """Closed dyadic interval [lo / UNIT, hi / UNIT]."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        check(type(lo) is int and type(hi) is int and lo <= hi, "invalid box")
        self.lo, self.hi = lo, hi

    @classmethod
    def of(cls, q):
        if isinstance(q, cls):
            return q
        if type(q) is int:
            return cls(UNIT * q, UNIT * q)
        check(isinstance(q, (str, Fraction)), "expected exact input")
        value = Fraction(q)
        num, den = value.numerator * UNIT, value.denominator
        return cls(num // den, ceil_div(num, den))

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, x):
        x = Box.of(x)
        return Box(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-Box.of(x))

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        if type(x) is int:
            a, b = self.lo * x, self.hi * x
            return Box(min(a, b), max(a, b))
        x = Box.of(x)
        vals = (self.lo * x.lo, self.lo * x.hi,
                self.hi * x.lo, self.hi * x.hi)
        return Box(min(vals) // UNIT, ceil_div(max(vals), UNIT))

    __rmul__ = __mul__

    def inverse(self):
        check(self.lo > 0, "expected a positive denominator")
        return Box(UNIT**2 // self.hi, ceil_div(UNIT**2, self.lo))

    def __truediv__(self, x):
        return self * Box.of(x).inverse()

    def __rtruediv__(self, x):
        return self.inverse() * x

    def __pow__(self, k):
        check(type(k) is int and k >= 0, "expected a natural power")
        if k == 0:
            return Box.of(1)
        if k == 1:
            return self
        b = self**(k // 2)
        b = b * b
        return b * self if k % 2 else b

    def sqrt(self):
        check(self.lo >= 0, "negative lower endpoint in square root")
        return Box(isqrt(self.lo * UNIT), isqrt(self.hi * UNIT) + 1)

    def cbrt(self):
        return Box(floor_cbrt(self.lo * UNIT**2),
                   floor_cbrt(self.hi * UNIT**2) + 1)

    def widen(self, radius):
        upper = Box.of(radius).hi
        check(upper >= 0, "negative radius")
        return Box(self.lo - upper, self.hi + upper)

    def inside(self, lo, hi):
        return Box.of(lo).hi < self.lo and self.hi < Box.of(hi).lo

    def outward(self, digits=14):
        scale = 10**digits

        def decimal(z):
            integer, remainder = divmod(abs(z), scale)
            return f"{'-' if z < 0 else ''}{integer}.{remainder:0{digits}d}"

        left = decimal(self.lo * scale // UNIT)
        right = decimal(ceil_div(self.hi * scale, UNIT))
        return f"[{left}, {right}]"


def logarithm(q):
    """log(q) by twice the atanh series in (q-1)/(q+1)."""
    z = (q - 1) / (q + 1)
    check(z.inside(0, "0.5"), "logarithm outside proved range")
    z2 = z * z
    value = Box.of(0)
    for j in reversed(range(LOG_TERMS)):
        value = value * z2 + Box.of(Fraction(1, 2*j + 1))
    return (2*z*value).widen(Fraction(4, 2**(2*LOG_TERMS + 1)))


def gamma_thirds(j):
    """Integrate x^(j/3-1) exp(-x) by Taylor on [0,64] plus a tail."""
    check(j in (1, 2), "only one and two thirds are used")
    order = 360
    coeff = Fraction(1)
    value = Fraction(0)
    for k in range(order + 1):
        value += coeff * Fraction(3 * 4**j, 3*k + j)
        coeff *= Fraction(-64, k + 1)
    remainder = abs(coeff) * Fraction(3 * 4**j, 3*(order+1) + j)
    return Box.of(value).widen(remainder + Fraction(1, 2**64))


def airy_zero():
    """Enclose the first zero of Ai(-z) using its defining ODE."""
    derivative = Box.of(3).cbrt() * gamma_thirds(2) / gamma_thirds(1)
    check(derivative.inside(0, 1), "invalid logarithmic derivative")

    def solution(z):
        check(z.inside(0, "2.34"), "outside Airy interval")
        total = Box.of(0)
        for start, term in ((0, Box.of(1)), (1, derivative * z)):
            total += term
            for k in range(start + 3, start + 3*32 + 1, 3):
                term = -term * z**3 / (k*(k-1))
                total += term
            # Remaining successive ratios are less than 1/2.
            total = total.widen(Box.of(Fraction(max(abs(term.lo), abs(term.hi)), UNIT)))
        return total

    left = Box.of("2.3381074104597670")
    right = Box.of("2.3381074104597671")
    check(solution(left).lo > 0 and solution(right).hi < 0, "Airy signs")
    return Box(left.lo, right.hi)


def rational_moments():
    """Integrate (3t-t^3)^j against the two rational measures, 1 <= t <= 2."""
    h = Box.of(Fraction(1, 10)).sqrt()
    shift = Box.of(Fraction(3, 50))
    mass = [Box.of(0) for _ in range(MOMENTS+1)]
    signed = [Box.of(0) for _ in range(MOMENTS+1)]
    for sign in (-1, 1):
        c = sign * shift / h
        first = [logarithm((2-c)/(1-c))]
        second = [1/(1-c)-1/(2-c)]
        for n in range(1, 3*MOMENTS+3):
            second.append(first[-1] + c * second[-1])
            first.append(Box.of(Fraction(2**n - 1, n)) + c * first[-1])
        for j in range(MOMENTS+1):
            one = two = Box.of(0)
            for i in range(j+1):
                power = j+2*i
                coef = (-1)**i * comb(j, i) * 3**(j-i)
                one += coef * (first[power+2] - first[power])
                two += coef * (second[power+2] - second[power])
            factor = (-sign*h)**j
            mass[j] += 3*one*factor/7
            signed[j] -= sign*3*two*factor/(49*h)
    check(mass[0].inside("0.6", "0.8"), "unexpected travel time")
    return h, shift, mass, signed


def rational_rule():
    """Compute all closed Newton-Cotes weights by exact cardinal polynomials."""
    n = DEGREE
    nodes = [Fraction(2*i-n, n) for i in range(n+1)]
    weights = []
    for x in nodes:
        poly, den = [Fraction(1)], Fraction(1)
        for y in nodes:
            if x == y:
                continue
            den *= x-y
            poly = ([-y*poly[0]] +
                    [poly[i-1]-y*poly[i] for i in range(1, len(poly))] +
                    [poly[-1]])
        weights.append(sum(poly[k] / (k+1) for k in range(0, n+1, 2)) / den)
    for k in range(n+1):
        actual = sum(x**k * w for x, w in zip(nodes, weights))
        check(actual == (0 if k % 2 else Fraction(1, k+1)), "polynomial exactness")
    norm = sum(abs(w) for w in weights)
    check(norm < 1000, "excessive quadrature norm")
    assembled = [Fraction(0) for _ in range(n*CELLS+1)]
    for block in range(CELLS):
        for i, w in enumerate(weights):
            assembled[block*n+i] += w/CELLS
    check(sum(assembled) == 1, "normalization")
    ratio = Fraction(2, CELLS)  # disk radius 1/4
    error = 300 * (1+norm) * ratio**(n+1) / (1-ratio)
    return [(Box.of(Fraction(i, n*CELLS)), Box.of(w))
            for i, w in enumerate(assembled)], error


def evaluate_moment(u, moments, rule):
    """Use a variable scaled by u+2.9 to compute H,H' and the cubic moments."""
    _, _, mass, signed = moments
    d = u + Box.of("2.9")
    check(d.inside("2.1", "2.15"), "outside moment bracket")
    m = [x/d**j for j, x in enumerate(mass)]
    g = [x/d**j for j, x in enumerate(signed)]
    # Dominates the tails of each series, including degree-two factors.
    k = MOMENTS+1
    tail = Fraction(20 * (k+2)**2, 3**k)
    partial = Box.of(0)
    reverse = []
    for a in reversed(m):
        partial += a
        reverse.append(partial)
    m1 = partial.widen(tail)
    d1 = m1 / d
    d2 = sum((j+1)*a for j, a in enumerate(m)).widen(tail) / d**2
    d3 = sum(((j+2)*(j+1)//2)*a for j, a in enumerate(m)).widen(tail) / d**3
    D = 2 * sum(g).widen(tail) / d
    J = sum((j+1)*a for j, a in enumerate(g)).widen(tail) / d**2
    nodes, error = rule
    integral = derivative = Box.of(0)
    for z, w in nodes:
        a = 1 - z*z
        ma = ms = Box.of(0)
        for v, suffix in zip(reversed(m), reverse):
            ma = ma*a + v
            ms = ms*a + suffix
        A = ma.widen(tail) / m1
        S = (ms.widen(tail) / m1).sqrt()
        denom = 1+z*S
        common = 2*w*d*A**2/denom
        integral += common*z/denom
        derivative += common/S
    H = u + integral.widen(error)
    Hp = derivative.widen(error)*d2/d1
    return H, Hp, d1, d2, d3, D, J


def compute():
    moments = rational_moments()
    rule = rational_rule()
    h, shift, masses, _ = moments
    period = masses[0]
    left = Box.of("-0.78472433684916")
    right = Box.of("-0.78472433684915")
    low_test = evaluate_moment(left, moments, rule)[0]
    high_test = evaluate_moment(right, moments, rule)[0]
    check(low_test.hi < 0 < high_test.lo, "moment signs")
    u = Box(left.lo, right.hi)
    H, Hp, d1, K, K3, D, J = evaluate_moment(u, moments, rule)
    check(H.lo < 0 < H.hi and D.hi < 0 and J.hi < 0, "moment check")
    Db = 2*J/Hp
    zeta = airy_zero()
    cf = Box.of(0)
    for sign in (-1, 1):
        speed = 7*(h - sign*shift)
        landing = 7*(2*h + sign*shift)
        delay = zeta * (25*speed*speed/(30*h)).cbrt()
        cf += delay * (speed+landing)/(speed*landing)
    print(f"Dyadic intervals with {BITS} fractional bits, moments 0 to {MOMENTS}")
    print(f"Closed Newton-Cotes degree {DEGREE} on {CELLS} subintervals")
    print("Outer quadrature error <=", Box.of(rule[1]).outward(27))
    print("H at lower trial point", low_test.outward(23))
    print("H at upper trial point", high_test.outward(23))
    print("First zero of Ai(-z)", zeta.outward(17))
    return [
        ("T_0", period), ("U_0(0)", u), ("H'(u)", Hp), ("c_0", d1/period),
        ("D_0", D), ("D'_0", Db), ("K_0", K), ("J_0", J), ("K_{3,0}", K3),
        ("C_f", cf), ("C_f / |D_0|", cf/(-D)), ("|D'_0| / K_0", (-Db)/K),
        ("-J_0 / K3", (-J)/K3), ("sqrt(-J_0/K3)", ((-J)/K3).sqrt()),
    ]


def verify_table(values):
    """Read only the decimal columns of the typeset table, after computing."""
    source = Path(__file__).resolve().parents[1] / "manuscript" / "scales.tex"
    pattern = r"&\s*\$(-?\d+\.\d+)\$\s*&\s*\$(-?\d+\.\d+)\$"
    entries = re.findall(pattern, source.read_text(encoding="utf-8"))
    check(len(entries) == len(values) == 14, "table must have 14 rows")
    for (left, right), (name, enclosure) in zip(entries, values):
        check(enclosure.inside(left, right), f"table mismatch for {name}")
        print(f"{name:<14s} {enclosure.outward()}")
    print("All 14 computed boxes are strictly inside the printed intervals.")


if __name__ == "__main__":
    verify_table(compute())
