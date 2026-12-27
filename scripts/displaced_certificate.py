"""Certificates for the finite comparison in the displaced-mass theorem.

The first calculation uses outward dyadic intervals, the second rational
bisection and convex trapezoids. No PDE or finite-parameter threshold is
computed. See manuscript/comparison.tex for definitions and proofs.
"""

from fractions import Fraction as Q
from math import factorial

from independent_enclosures import Box, UNIT, check


def exp_upper(r):
    check(0 <= r <= 1, "exponential argument")
    return sum(r**j / factorial(j) for j in range(11)) + Q(2, factorial(11))


def geometry():
    # Bound the decreasing M at the left endpoint of each interval
    # and the increasing H and Lambda at the right endpoint.
    z = [Q(x) for x in ("0", ".25", ".5", ".75", ".9", "1")]
    M = [850, 609, 463, 368, 325]
    H = [1080, 1261, 1512, 1692, 1825]
    L = [195, 431, 653, 779, 860]
    for i in range(5):
        m, h, l = (Q(row[i], 1000) for row in (M, H, L))
        check(m**2 * (1+z[i])**3 >= Q(".85")**2, "bound on M")
        right = z[i+1]
        r = Box.of(".85") / (1 + Box.of(right)).sqrt()**3
        exponent = 2*right**2*r
        check((exponent/(1-r)).inside(0, l), "bound on Lambda")
        check(exp_upper(Q(exponent.hi, UNIT)) < h, "bound on H")
        J = 1 + Q(".06")*h
        p = J*(1 + exp_upper(J*m))-1
        check(p < Q("2.8") and h*p < Q("3.2"), "lower translation")
        check(exp_upper(l)*p < Q("4.2") and l*exp_upper(l) < Q("2.1"),
              "upper translation")
    positive_loss = Q(".046")*Q("2.1")
    check(Q(".20")*Q("4.2")+positive_loss < 1, "increase")
    check(Q(".20")*Q("3.2")+positive_loss < Q(3, 4), "short decrease")
    check(8*Q(".014")*Q("3.2")+positive_loss < Q(1, 2), "long decrease")
    print("All five geometric intervals and three comparison inequalities verified.")


def cubic(t):
    return (t**3-3*t+2)/4


def logarithm(v, terms=10):
    r = (v-1)/(v+1)
    check(r.inside("-0.7", "0.7"), "logarithm")
    value = 2*sum(r**(2*j+1)/(2*j+1) for j in range(terms))
    size = Q(max(abs(r.lo), abs(r.hi)), UNIT)
    degree = 2*terms+1
    return value.widen(2*size**degree/(degree*(1-size*size)))


def energy_test():
    d, z, j = Q(".45"), Q(".66"), Q("1.78")
    low, high, min_w = Q(".629"), Q(".763"), Q(".525")
    down, up = Q(".105"), Q(".239")
    cut, moment = Q(".387"), Q(".023")
    check(z/(1-z*z) > d/cut and 1/(1-z*z) < j, "crossing")
    check(2*z*j*d < Q("1.06") and (1+z)*j/2 < Q("1.48"), "upper endpoint")
    check(2*down/low < Q(".34") and (up+Q("1.06")*moment/cut)/high < Q(".4"),
          "positive row bound")
    check(logarithm(Box.of(2)).inside(0, ".694"), "log 2")
    loss = (Q(".255")/(low-2*down) + Q(5, 3)*down/min_w*Q(".694")
            + Q("1.48")*d*moment/(Q(".6")*min_w*cut))
    check(loss < Q(".97"), "energy cost")
    print("Upper bound for the three energy costs", Box.of(loss).outward(8))


def primitive_test():
    check(Q("3.1622776")**2 < 10 < Q("3.1622777")**2, "radical bracket")
    root = Box.of("3.16227765").widen(".00000005")
    a = root*Q(".06")
    bounds = {387: 1651136, 388: 1651907, 613: 1802969, 612: 1802376}
    q = {0: Box.of(1), 1000: Box.of(2)}
    for j, t in bounds.items():
        check(cubic(Q(t-1, 10**6)) < Q(j, 1000) < cubic(Q(t+1, 10**6)),
              "cubic root")
        q[j] = Box.of(Q(t, 10**6)).widen(Q(1, 10**6))

    def slope(j):
        u, v = q[j], q[1000-j]
        return 4*root/21*(1/((v*v-1)*(v-a)**2) - 1/((u*u-1)*(u+a)**2))

    def J(b, v):
        return 3*root/28*(v*v/2-b*v+(b*b-1)*logarithm(v+b))

    def integral(i, j):
        return (J(a, q[j])-J(a, q[i])+J(-a, q[1000-i])-J(-a, q[1000-j])
                - Box.of(".525")*Q(j-i, 1000))

    check(slope(387).hi < 0 < slope(388).lo, "minimizer")
    check((root/7*(1/(q[388]+a)+1/(q[613]-a))).inside(".525", 1), "minimum")
    check((4/(root*Q("2.9")-2)).inside(0, ".56"), "fold ratio at S=0")
    check((root/7*(1/(1+a)+1/(2-a))).inside(".629", ".630"), "low fold")
    check((root/7*(1/(2+a)+1/(1-a))).inside(".763", ".764"), "high fold")
    check((1+(root*Q("2.9")-2)/8).inside(1, "1.90"), "inverse kernel ratio")
    check(2*(Q(".630")-Q(".525")) < Q(".629"), "low endpoint margin")
    check(Q(".764")-Q(".525")+Q(".023")/Q(".387") < Q(".30"), "weighted variation")
    check(Q("1.90")*Q(".30") < Q(".763"), "high endpoint margin")
    print("Inverse derivative test holds for every negative d with S below the fold and b=0.")
    low, high = integral(0, 388), integral(387, 1000)
    check(low.inside(0, ".0069") and high.inside(0, ".023"), "primitive test")
    print("Integrals of W-0.525 by antiderivatives")
    print("[0,0.388]", low.outward(8), "[0.387,1]", high.outward(8))
    check((root/(7*(1+a))).inside(0, ".38"), "low branch value")
    check((2/(Box.of(3).sqrt()*(1+a))).inside(0, ".972"), "square-root factor")
    check((4*root/(63*(2-a)**2)).inside(".061", ".062"), "high branch tangent")
    check(Q(".623")**2 > Q(".388"), "endpoint square root")
    bound = (Q(".105")/2*logarithm(2/Box.of(".387"), 20)
             + Q(".38")*logarithm(1+Box.of(".972")*Q(".623"), 20)
             - Q(".061")*Q(".388")/2)
    check(bound.inside(0, ".255"), "logarithmic moment of decrease")
    print("Analytic majorant of the low endpoint moment", bound.outward(8))


def log_upper(v):
    """Rational upper sum for log(v), v >= 1. Reduce to [1,2]."""
    def series(x):
        r = (x-1)/(x+1)
        return 2*(sum(r**(2*k+1)/(2*k+1) for k in range(9))
                  + r**19/(19*(1-r*r)))

    check(v >= 1, "rational logarithm")
    j = 0
    while v > 2:
        v /= 2
        j += 1
    return series(v)+j*series(Q(2))


def convex_test():
    # Independently use the algebraic relation for the two inverse roots.
    # With u=(q(t)+q(1-t))/2, v=(q(1-t)-q(t))/2, u^2=3(1-v^2).
    # W >= 2 sqrt(10/3)/7 * (1+v^2/2+(v-a)^2/3).
    minimum_squared = Q(40, 147)*(1+Q(".036")/5)**2
    check(minimum_squared > Q(".525")**2, "quadratic lower bound")
    n = 512
    scale = 10**12
    radical_lo, radical_hi = Q(3162277660168, scale), Q(3162277660169, scale)
    check(radical_lo**2 < 10 < radical_hi**2, "independent radical")

    def inverse(t):
        l, r = scale, 2*scale
        while r-l > 1:
            mid = (l+r)//2
            if cubic(Q(mid, scale)) < t:
                l = mid
            else:
                r = mid
        check(cubic(Q(l, scale)) <= t <= cubic(Q(r, scale)), "inverse")
        return Q(l, scale), Q(r, scale)

    def interval(t):
        x, y = inverse(t), inverse(1-t)

        def value(root, i):
            return (1/(x[i]/root+Q(".06"))+1/(y[i]/root-Q(".06")))/7

        return value(radical_lo, 1), value(radical_hi, 0)

    # Compare values on either side of .3875, using strict convexity.
    l, center, r = Q(".387"), Q(".3875"), Q(".388")
    check(interval(center)[1] < min(interval(l)[0], interval(r)[0]), "minimum bracket")
    check(interval(Q(0))[1] < Q(".630"), "value at 0")

    def trapezoid(a, b):
        # Round up before summation to keep denominators small.
        h = (b-a)/n
        samples = [interval(a+h*k)[1]-Q(".525") for k in range(n+1)]
        upper = [Q(-((-w*scale)//1), scale) for w in samples]
        return h*(sum(upper)-(upper[0]+upper[-1])/2)

    low, high = trapezoid(Q(0), r), trapezoid(l, Q(1))
    check(low < Q(".0069") and high < Q(".023"), "convex trapezoids")

    def upper_string(value):
        k, f = divmod(-((-value*10**8)//1), 10**8)
        result = f"{k}.{f:08d}"
        check(value <= Q(result) < value + Q(1, 10**8), "upward decimal")
        return result

    print("Upper bounds by 512 convex trapezoids on each interval")
    print("[0,0.388]", upper_string(low), "[0.387,1]", upper_string(high))
    # Independent bound for the logarithmic moment. Put t=r^2. On the
    # first cell |dW/dr| on the decreasing arc is at most 0.37.
    # Indeed q-1=2r/sqrt(q+2) implies dq/dr <= 2/sqrt(3).
    value = radical_hi/7/(1+Q(".06")*radical_lo)**2
    check(4*value**2/3 < Q(".37")**2, "first cell derivative")
    majorant = Q(".37")/n*(1+log_upper(Q(2*n*n))/2)
    for k in range(1, n):
        left = Q(k, n)**2
        if left >= r:
            break
        right = Q(k+1, n)**2
        # For a cell touching the minimum bracket, use the algebraic lower bound.
        end = interval(right)[0] if right <= l else Q(".525")
        drop = interval(left)[1]-end
        check(drop >= 0, "decrease on the cell")
        cost = drop*log_upper(2/left)/2
        majorant += Q(-((-cost*scale)//1), scale)
    check(majorant < Q(".255"), "independent weighted sum")
    print("Upper sum on the square-root grid", upper_string(majorant))
    check(Q(".630")-Q(".525") <= Q(".525")*Q(".20"), "total decrease")
    check(Q(".0069") < Q(".525")*Q(".014"), "first moment of decrease")
    check(Q(".023") < Q(".525")*Q(".046"), "first moment of increase")
    print("Cubic reciprocal speed passes all three integral tests.")


if __name__ == "__main__":
    geometry()
    primitive_test()
    convex_test()
    energy_test()
