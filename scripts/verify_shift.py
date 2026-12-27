"""Recompute the two displaced-mass covers and the estimates at the open end."""
from fractions import Fraction
from math import ldexp, nextafter, inf
from pathlib import Path
from random import Random
import re
import subprocess
from tempfile import TemporaryDirectory

from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[1]


def require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def test_dyadics(exe):
    """A separate arithmetic regression. The covers do not use random points."""
    ctx.prec = 512
    rng = Random(241699)
    cases = []
    for k in [-180, -64, -52, -38, -1, 0, 1, 11, 52, 60, 173]:
        b = ldexp(1., k)
        for y in [nextafter(b, 0), b, nextafter(b, inf)]:
            for x in [1., -1., 0., b, -b, nextafter(-b, 0), nextafter(-b, -inf)]:
                cases.append((x, y))
    for _ in range(4096):
        x = ldexp(1+rng.random(), rng.randint(-180, 180))
        y = ldexp(1+rng.random(), rng.randint(-180, 180))
        cases.append((x if rng.getrandbits(1) else -x, y))

    data = "\n".join(f"{x.hex()} {y.hex()}" for x, y in cases)+"\n"
    output = subprocess.check_output([str(exe), "--probe"], text=True, input=data)
    for (x, y), line in zip(cases, output.splitlines(), strict=True):
        nums = list(map(float.fromhex, line.split()))
        require(len(nums) == 14, "wrong number of dyadic bounds")
        a, b = Fraction(x), Fraction(y)
        for j, exact in enumerate([a+b, a-b, a*b, a/b]):
            require(Fraction(nums[2*j]) <= exact <= Fraction(nums[2*j+1]),
                    f"rational check {x} {y} {j}")
        l, h = map(Fraction, nums[8:10])
        require(0 <= l and l*l <= b <= h*h, f"square root check {y}")
        for j, val in enumerate([arb(y).log(), arb(max(-10., min(10., x))).exp()], 5):
            require(arb(nums[2*j]) <= val <= arb(nums[2*j+1]),
                    f"transcendental check {x} {y} {j}")
    print(len(cases), "dyadic endpoint checks against exact fractions and 512-bit balls")


def analytic_end():
    """Scalar comparisons after the analytic monotonicity arguments."""
    ctx.prec = 224
    Q = arb
    count = 0

    def prove(ok, label):
        nonlocal count
        require(ok, label)
        count += 1

    ell = Q(32)
    delta = (-ell).exp()
    lo, hi = Q(".448"), Q(".449")
    level = (Q(29)/40)*Q(10).sqrt()-Q(1)/2
    prove(47*Q(2).log() > ell and delta < Q("1.27e-14"), "floor cutoff")
    prove(4*lo < level-delta and level < 4*hi, "displacement")
    C = (1+(level+delta)/2)*4/3
    R = (delta/lo).sqrt()
    cap = Q("1.7e-7")
    prove(C < Q("2.54") and R < cap, "ceiling and tail")
    prove((2*C+delta).log() < Q("1.65"), "conformal length")
    prove(lo*(2-R) > Q(".89"), "mass derivative")
    z = Q(".999")
    v = 1+lo*(z-1/z)
    prove((v+(v*v+4*lo/z).sqrt())/2 > Q("1.33"), "upper shift minimum")
    prove((1+Q(".9")+Q("2.8").sqrt())/2 < Q("1.79"), "upper shift maximum")
    prove(Q(".525")*Q("1.79") < Q(".95"), "mean shift")
    prove(Q(".525")/Q(".548") > Q(".958"), "pressure factor")
    prove(Q(".45")*Q(".613")/Q(".387") < Q(".72") and
          Q(".72").exp()-1 < Q("1.5")*Q(".72"), "motion of the upper atom")
    prove(2*Q(2).log() < Q("1.387"), "diagonal at zero")
    prove(Q(".37")/2*(4*(2+Q(2).log()/2)+8)
          + Q(".239")*(2+(2/Q(".387")).log()/2)/Q(".387").sqrt().sqrt() < 5,
          "weighted variation")
    prove(Q(".765") < Q(".77") and (Q(".77")*(2+Q(2).log()/2)+15)/Q(".525") < 40,
          "tail coefficient")
    prove(4*56*(-Q(56)*(Q(1)/Q("1.2")-Q(1)/Q("4.8"))).exp() < 1,
          "decaying response")
    prove(63*40*(-Q(56)/5).exp() < Q(".035"), "monotone extension")
    a = (ell-2*ell.log()-Q("2.1"))/Q(".9")
    b = Q("1.12")*ell
    prove(a > Q("25.5") and (a-1)*Q("1.33") > ell and
          (1-2/ell)*Q("1.33") > Q(".9"), "lower comparison pressure")
    prove(1/(2*Q("1.12")) < lo, "upper comparison pressure")
    Y = Q("1.01")*b*delta
    prove(Q(".99")/(1-Y/2) < 1 and Q("1.01")*(1-Q(".95")*b*Y)>1,
          "radius of the reference state")
    y0 = (1-1/(Q(".95")*Q("25.5"))).sqrt()
    prove((Q("1.99")/(Q("1.01")*Q("3.8"))).log()
          -2/(1+y0)+2*Q(".9").log() > -Q("2.1"), "interior trial mass")
    prove(1/(Q(".5")-Q(".95")*b*cap) < Q("2.01")
          and Q("2.01")/Q(".99") < Q(".89").exp(), "low contact")
    prove(1/(1-2*Q(".95")*b*cap)<Q("1.01"), "low stopping point")
    prove(((Q("2.1")/Q(".99")+Q(".51"))/(2-cap)).sqrt()<Q("1.16")
          and (1-cap/2)/Q("2.01")>Q(".49")
          and Q("1.16")/(Q(".49")*(1+Q(".89")*Q("24.5"))) < 1, "low coefficient")
    prove(Q("1.01")*(C+delta/2) < Q("2.6"), "high reference ratio")
    prove(b+(Q("2.6")*b).log()/Q(".89") < Q("1.3")*ell
          and 1/(1-Q(".95")*Q("1.3")*ell*cap)<Q("1.01"), "high stopping point")
    prove((Q("1.01")+Q(".51")*Q("1.01"))/(2-cap)<Q(".77")
          and (Q(".77")*Q("1.01")).sqrt()/4<Q(".23")
          and C*Q(".77")/4<Q(".49"), "high Hardy bound")
    u = (Q("2.6")*Q("25.5")).log()/Q(".89")
    prove((Q(".23")*u+Q(".49")*u*u)/Q("25.5") < Q(".48")
          and (1-cap/2)*(1-(-Q(".89")).exp()) > Q(".58"), "contact contradiction")
    prove(Q("1.44")*Q.pi()**2/(6*(1-R/2)*Q("1.5")*Q("1.33")*(2-R)) < Q(".6")
          and Q("1.5")*lo > Q(".6"), "cap pressure")
    prove(Q("5.37")/((Q("5.37")/Q(".958")).exp()-1)>Q(1)/64
          and 64*Q("1.5")*C/(1-cap/2)<245, "tail density and excess")
    prove((980*cap+cap**2)/4 < Q(".01")**2, "outside coefficient")

    def integral(sup, area):
        j, M = Q(sup), Q(area)
        prove(1/(1+(1-M/(ell*j)).sqrt()) < Q(".52"), "integral of the cap")
        return M/ell*((4*ell*j/M).log()/2+Q(".52"))

    X = (ell+Q("1.65"))/2
    main = X.sqrt()*integral(".8", "1.8")+integral("1.1", "3.2")
    prove(main<Q(".83"), "interior contribution")
    prove(2*X.sqrt()*Q(".8")*cap < Q(".00001")
          and cap/(2-cap)<Q(".000001"), "interface and exterior diagonal")
    prove(Q(".83001")+(4*Q("1.8")/ell+Q(".008"))**2/Q(".999999") < Q(31)/32,
          "Schur complement")
    print(count, "scalar comparisons for the analytic end and response bounds")


def cover(exe, name, label):
    out = subprocess.check_output([str(exe)], cwd=ROOT)
    require(out == (ROOT/"notes"/f"shift-{name}.txt").read_bytes(),
            f"{label} enclosure record changed")
    rows = [s.split() for s in out.decode().splitlines() if s[0].isdigit()]
    require(sorted(int(r[0]) for r in rows) == list(range(8)), f"{label} mass bands")
    totals = [0]*5
    for row in rows:
        require(len(row) == 9 and int(row[6]) == 0, f"{label} unresolved cell")
        values = list(map(int, row[1:6]))
        a, b, c, d, e = values
        require(b >= a > 0 and c > 0 and d >= e >= 0, f"{label} counts")
        require(max(map(float, row[7:])) < .969, f"{label} diagonal record")
        totals = [x+y for x, y in zip(values, totals)]
    print(label, *totals)
    return [label, *map(str, totals)]


def verify():
    analytic_end()
    rows = []
    with TemporaryDirectory() as temp:
        binary = Path(temp)/"recompute"
        for name, label in [("enclosures", "Binary"), ("dyadic", "Dyadic")]:
            subprocess.run(["g++", "-std=c++20", "-O3", "-fno-fast-math",
                            "-ffp-contract=off", "-pedantic", "-Wall", "-Wextra",
                            f"scripts/shift_{name}.cpp", "-o", str(binary)], cwd=ROOT,
                           check=True)
            if name == "dyadic":
                test_dyadics(binary)
            rows.append(cover(binary, name, label))
    source = (ROOT/"manuscript/shiftcheck.tex").read_text(encoding="utf-8")
    written = [re.split(r" *& *", line.strip()) for line in
               re.findall(r"(?m)^(?:Binary|Dyadic) *&[ 0-9&]+", source)]
    require(written == rows, "moving observation table")
    print("Both covers matched the table. All eight mass bands passed.")


if __name__ == "__main__":
    verify()
