#!/usr/bin/env python3
"""
Standalone, zero-dependency exact-arithmetic verifier for our Heilbronn square n=65
world-record configuration (0.001394916221702104959323374821, +1.003381%).

Uses ONLY Python's standard library (fractions.Fraction, math.lcm, pathlib).
No floating-point arithmetic is used in any feasibility or bound check.
"""
import math
import pathlib
import sys
from decimal import Decimal, Context
from fractions import Fraction

PREV_NUM = int(
    "27621178697682151803106684343079978356207994798271567581955201573938581359748897"
    "27494907872990759152209675871448864883957687965940821327467454755421815164159387"
    "61925493742735818711294429262335283247786713885080115918978204737715676370824804"
    "55017018444636647607796128803990845620197617666472307168254807391353786314275420"
    "202803135955195350899871079961834713242764338882578426151975408611950859455633"
)
PREV_DEN = 2 * (10 ** 400)


def verify_square_file(coord_path: pathlib.Path, expected_n: int = 65) -> None:
    pts = []
    for raw in coord_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        xs, ys = line.split()
        pts.append((Fraction(xs), Fraction(ys)))

    assert len(pts) == expected_n, f"Expected {expected_n} points, got {len(pts)}"
    assert len(set(pts)) == expected_n, "Duplicate points detected"

    for i, (x, y) in enumerate(pts):
        assert Fraction(0) <= x <= Fraction(1), f"Point {i}: x={x} out of [0,1]"
        assert Fraction(0) <= y <= Fraction(1), f"Point {i}: y={y} out of [0,1]"

    D = 1
    for x, y in pts:
        D = math.lcm(D, x.denominator, y.denominator)

    X = [int(x * D) for x, _ in pts]
    Y = [int(y * D) for _, y in pts]

    min_det = None
    min_triple = None
    ties = 0
    triples = 0
    n = len(pts)
    for i in range(n - 2):
        xi, yi = X[i], Y[i]
        for j in range(i + 1, n - 1):
            dx, dy = X[j] - xi, Y[j] - yi
            for k in range(j + 1, n):
                det = abs(dx * (Y[k] - yi) - dy * (X[k] - xi))
                triples += 1
                if min_det is None or det < min_det:
                    min_det = det
                    min_triple = (i, j, k)
    # Count exact near-ties within 1e-9 relative tolerance
    bound_tie = min_det * (10**9 + 1)
    for i in range(n - 2):
        xi, yi = X[i], Y[i]
        for j in range(i + 1, n - 1):
            dx, dy = X[j] - xi, Y[j] - yi
            for k in range(j + 1, n):
                det = abs(dx * (Y[k] - yi) - dy * (X[k] - xi))
                if det * 10**9 <= bound_tie:
                    ties += 1

    exact_area = Fraction(min_det, 2 * D * D)
    prev_area = Fraction(PREV_NUM, PREV_DEN)
    rel_gain = float((exact_area - prev_area) / prev_area) * 100.0

    assert triples == math.comb(expected_n, 3)
    assert exact_area > prev_area, "Did not beat previous record!"

    print("================================================================")
    print("INDEPENDENT EXACT-RATIONAL VERIFICATION: PASS")
    print(f"  File:            {coord_path}")
    print(f"  Points:          {n} (all strictly in [0, 1]^2)")
    print(f"  Common denom D:  {D}")
    print(f"  Triples checked: {triples} (= C({n}, 3))")
    print(f"  Min twice-det:   {min_det}")
    print(f"  Exact area:      {exact_area.numerator} / {exact_area.denominator}")
    ctx = Context(prec=35)
    dec_exact = ctx.divide(Decimal(exact_area.numerator), Decimal(exact_area.denominator))
    print(f"  Decimal (30d):   {dec_exact:.30f}")
    print(f"  Min triple:      {min_triple} ({ties} triangles within 1e-9 rel. of min)")
    print(f"  Previous record: {float(prev_area):.15f}")
    print(f"  Relative gain:   +{rel_gain:.6f}% (EXACT: new > prev = {exact_area > prev_area})")
    print("================================================================")


if __name__ == "__main__":
    p = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else (
        pathlib.Path(__file__).resolve().parent / "data" / "square-n65" / "coordinates.txt"
    )
    verify_square_file(p, 65)
