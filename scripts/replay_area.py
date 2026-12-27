"""Reproduce and audit the dyadic half-line bounds of (A.38), no mass cover.

Normally compiles only the preamble entry point and checks the row transcript.
With --saved, audit the supplied integers without a compiler. The entry point
with --stage installs a matching transcript only after the numerical checks.
"""

import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import accumulate
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "scripts/shift_dyadic.cpp"
RECORD = ROOT / "notes/shift-dyadic.txt"
TRACE = ROOT / "evidence/area-rows.txt"
FLAGS = ("-std=c++20 -O3 -fno-fast-math -ffp-contract=off -pedantic "
         "-Wall -Wextra -Wno-unused-function").split()
# The two affected outputs, in the order of the columns in (A.38).
LIMITS = (("J", Q(3, 4), Q(7, 4), Q(4, 5), Q(9, 5)),
          ("H", Q(1), Q(25, 8), Q(11, 10), Q(16, 5)))
N = 48 * 48
# Columns after i are raw pairs (integer significand, exponent). A is the
# C++ cumulative upper area *after* row i, zero at i=N. No decimal conversions.
FIELDS = b"i G_m G_e J_m J_e H_m H_e AJ_m AJ_e AH_m AH_e\n"
DUMP = r"""
        std::fprintf(stderr, "%d", i);
        for (F f : {e[i].edge,z.J,z.pairing,an,aa})
            std::fprintf(stderr, " %lld %d", (long long)f.m, f.e);
        std::fputc('\n', stderr);
"""


def require(test, reason):
    if not test:
        raise ArithmeticError(reason)


def compile_preamble():
    """Use the production preamble, and an identical copy with integer logging."""
    source = SOURCE.read_text()
    prefix, mark, _ = source.partition("\nint main(")
    require(mark and prefix.count("globalTable(slices(224));") == 1, "production call")
    begin = prefix.index("void globalTable(")
    end = prefix.index("\n}\n", begin) + 2
    table = prefix[begin:end]
    hook = '\n    }\n    need(norm<.75'
    require(table.count(hook) == 1, "end of area loop")
    trace = table.replace("void globalTable(", "void tracedTable(").replace(
        hook, DUMP + hook)
    # Neither invocation can descend into cover_all. The uninstrumented call
    # retains the original checks and decimal formatting. They must agree.
    unit = (prefix + "\nnamespace {\n" + trace + "\n}\n"
            "int main() { globalTable(slices(224)); tracedTable(slices(224)); }\n")
    scratch = ROOT / ".work"
    scratch.mkdir(exist_ok=True)
    with TemporaryDirectory(dir=scratch) as tmp:
        exe = Path(tmp) / "area"
        cpp = exe.with_suffix(".cpp")
        cpp.write_text(unit)
        subprocess.run(["g++", *FLAGS, str(cpp), "-o", str(exe)], check=True)
        result = subprocess.run([str(exe)], check=True, capture_output=True)
    header = RECORD.read_bytes().splitlines(keepends=True)[0]
    require(result.stdout == header * 2, "both preambles vs the saved first line")
    return FIELDS + result.stderr


def decode(m, e):
    require((m == 0 and e == 0) or (2**52 <= m < 2**53 and -200 < e < 0),
            "nonnegative normalized dyadic")
    return Q(m) * Q(2)**e


def read_rows(data):
    header, *body = data.splitlines(keepends=True)
    require(header == FIELDS and len(body) == N+1, "transcript schema")
    rows = []
    for i, line in enumerate(body):
        idx, *v = map(int, line.split())
        require(idx == N-i and len(v) == 10, "descending row indices")
        rows.append(tuple(decode(m, e) for m, e in zip(v[::2], v[1::2], strict=True)))
    rows.reverse()
    require(rows[0][0] == 0 and 56 < rows[-1][0] < 58, "cutoffs")
    # rows(48,true) represents i/48 by its nearest binary64 value. Check the
    # pressure bound in (A.6) at those knots, including both exact endpoints.
    prev = Q(0)
    for i in range(1, N+1):
        nominal = Q(i, 48)
        step = spacing(nominal)
        ell = round(nominal / step) * step
        require(prev < ell and ell + min(ell, ell**2/8)/5 <= rows[i][0],
                f"mesh or upper bound G_{i}")
        prev = ell
    require(prev == 48, "last finite pressure knot")
    return rows


def spacing(x):
    """Spacing of nonnegative 53-bit dyadics at x>0."""
    power = x.numerator.bit_length() - x.denominator.bit_length()
    if Q(2)**power > x:
        power -= 1
    return Q(2)**(power-52)


def ceil_grid(x, step):
    return -(-x // step) * step


def up(x):
    return ceil_grid(x, spacing(x)) if x else Q(0)


def check_charges(rows, k, label, exact):
    """Check each difference of saved areas by integers, without emulating rounding."""
    # All denominators are powers of two. In common units 1/D, a difference
    # of cumulative areas must be multiplied by D to compare it to a product.
    D = max(x.denominator for row in rows for x in row)
    require(D & (D-1) == 0, "dyadic common denominator")

    def ticks(x):
        scale, remainder = divmod(D, x.denominator)
        require(remainder == 0, "common grid")
        return x.numerator * scale

    edges = [ticks(row[0]) for row in rows]
    heights = [ticks(row[k]) for row in rows]
    areas = [ticks(row[k+2]) for row in rows]
    total = 0
    for i in range(N):
        # A direct search on the closed suffix, independent of the recurrence.
        cell = (edges[i+1]-edges[i]) * max(heights[i:])
        require((areas[i]-areas[i+1])*D >= cell, f"{label} undercharge at cell {i}")
        total += cell
    require(areas[-1] == 0 and Q(total, D*D) == exact, "integer area check")
    print(f"{label} all {N} charges dominate their cells on the 2^-{D.bit_length()-1} grid")


def check_component(rows, k):
    label, height, area, height_ext, area_ext = LIMITS[k-1]
    values = [row[k] for row in rows]
    # Include row N for [ell_N,infinity). Integrate the resulting step
    # function on the increasing grid, separately from directed accumulation.
    suffix = list(accumulate(reversed(values), max))[::-1]
    widths = [b[0] - a[0] for a, b in zip(rows, rows[1:])]
    require(min(widths) > 0 and min(values) >= 0, "mesh and signs")
    exact = sum(w*h for w, h in zip(widths, suffix[:-1], strict=True))
    shifted = sum(w*h for w, h in zip(widths, suffix[1:], strict=True))
    changes = sum(a > b for a, b in zip(suffix, suffix[1:]))
    require(rows[N][k+2] == 0, "terminal row receives no width")
    # The C++ sum aligns a difference at the coarser input spacing. For products
    # and positive additions the result is rounded up at the result spacing.
    directed = old = Q(0)
    for i in reversed(range(N)):
        w = ceil_grid(widths[i], spacing(rows[i+1][0]))
        directed = up(directed + up(w*suffix[i]))
        old = up(old + up(w*suffix[i+1]))
        require(rows[i][k+2] == directed, f"{label} cumulative area at row {i}")
    require(0 < suffix[0] < height and 0 < shifted <= old < exact <= directed < area,
            f"{label} strict dyadic bounds")
    budget = Q(7, 200)
    require(max(height, budget/63) < height_ext and area + budget < area_ext,
            "extension to (A.36)")
    check_charges(rows, k, label, exact)
    print(f"{label} maximum {suffix[0]} < {height}")
    print(f"{label} strict height losses with old indexing {changes} of {N}")
    print(f"{label} shifted exact {shifted}, shifted directed {old} (superseded)")
    print(f"{label} corrected exact {exact}")
    print(f"{label} corrected directed {directed} < {area}, slack {area-directed}")
    # This is a lossless alternative notation for a 53-bit endpoint.
    require(Q(float(directed)) == directed, "hexadecimal representation")
    print(f"{label} directed hex {float(directed).hex()}, all {N} partial sums match")
    return suffix[0], old, directed


def exp_lower(x, degree):
    term = total = Q(1)
    for j in range(1, degree+1):
        term *= x / j
        total += term
    return total


def check_budget():
    # Lower Taylor sums suffice since all omitted terms are positive.
    d = 1 / exp_lower(Q(32), 80)
    require(d < Q(1, 2**46), "delta box")
    # By (7.8), 4a + delta + 1/2 = 29 sqrt(10)/40. Equations (7.10)-(7.11)
    # give r <= rho <= sqrt(delta/a). Check only the input box for (A.38).
    lo, hi = Q(448, 1000), Q(449, 1000)
    require((4*lo + Q(1, 2**46) + Q(1, 2))**2 < 10*Q(29, 40)**2 <
            (4*hi + Q(1, 2))**2, "displacement from delta")
    r = Q(17, 10**8)
    require(d < lo*r*r and r < Q(1, 2**10), "exterior length")
    # L(1) in (A.1) is increasing in a,z and solves x^2-A_1 x-a/z=0.
    # Test 133/100 below the positive root at the two lower inputs.
    z, x = Q(999, 1000), Q(133, 100)
    require(1-Q(1, 2**10) > z and x*x-(1+lo*(z-1/z))*x-lo/z < 0, "lower shift")
    require(63*40 / exp_lower(Q(56, 5), 32) < Q(7, 200), "extension budget")
    cost = Q(83001, 100000) + (4*Q(9, 5)/32 + Q(1, 125))**2 / Q(999999, 1000000)
    require(cost < Q(31, 32), "open-end Schur complement")
    print("Dyadic input box from (7.8)-(7.11) and (A.1)-(A.2):")
    print("delta < 2^-46, 0.448 < a < 0.449, r < 17/10^8 < 2^-10, D > 133/100.")
    print("63*40 exp(-56/5) < 7/200. The (A.38) caps imply both pairs in (A.36).")
    print(f"With the other bounds of A.6, (7.33) costs at most {cost} < 31/32.")


def verify(data):
    rows = read_rows(data)
    print("Dyadic half-line check (A.38). No bounded mass intervals executed.")
    print("C++ SHA-256", sha256(SOURCE.read_bytes()).hexdigest())
    print("Integers SHA-256", sha256(data).hexdigest())
    print(f"{N+1} rows, {N} positive widths, cutoff {rows[-1][0]} in (56,58)")
    print("Every G_i dominates (A.6) on the represented grid from ell=0 to 48.")
    j, old_j, new_j = check_component(rows, 1)
    h, old_h, new_h = check_component(rows, 2)
    tex = (ROOT / "manuscript/shiftcheck.tex").read_text()
    block = tex.split(r"\label{eq:finiteenvelope}", 1)[1].split(r"\end{equation}", 1)[0]
    sums = re.findall(r"([JH])_\* & [^&]+ & [^&]+ & (\d+)\\cdot 2\^\{-(\d+)\}", block)
    require([(label, Q(int(m), 2**int(e))) for label, m, e in sums] ==
            [("J", new_j), ("H", new_h)], "dyadic integral column of (A.38)")
    print("The two directed endpoints are exactly the last column of (A.38).")
    # Formatting is a separate consistency check, never an inequality test.
    def formatted(a, b):
        return ("norm %.7f %.7f pairing %.7f %.7f edge %.7f\n" %
                (j, a, h, b, rows[-1][0])).encode("ascii")
    original = formatted(old_j, old_h)
    current = formatted(new_j, new_h)
    saved, suffix = RECORD.read_bytes().split(b"\n", 1)
    require(current == saved + b"\n", "new printed values")
    base = dict(line.split("  ") for line in (ROOT / "evidence/base.sha256")
                .read_text().splitlines())
    require(base.get(sha256(original + suffix).hexdigest()) == "notes/shift-dyadic.txt",
            "reconstruction of original log from displaced sums")
    print("Old first line reconstructed with unchanged suffix. Original SHA-256 matches.")
    print("R1 first line", current.decode().strip())
    check_budget()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--saved", action="store_true", help="audit only the saved integers")
    mode.add_argument("--stage", action="store_true", help="install the verified integers")
    options = parser.parse_args()
    rows = TRACE.read_bytes() if options.saved else compile_preamble()
    verify(rows)
    if options.stage:
        TRACE.write_bytes(rows)
    else:
        require(TRACE.read_bytes() == rows, "saved integer transcript")
