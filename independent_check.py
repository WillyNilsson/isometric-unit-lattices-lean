"""Independent exact checks for the degree-twelve log-unit counterexample.

This module reads the manuscript, not verify.py or its arithmetic routines.
It uses generic polynomial division, integer determinants and rational matrix
arithmetic. It checks finite data and the universal coordinate identities;
the number-field and saturation theorems are established in the Lean project.
ChatGPT performed this additional audit under Willy Nilsson's direction.
"""
from __future__ import annotations

import ast
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent
MODULUS = [-1, -2, 1, 1]


def require(condition, label):
    if not condition:
        raise ValueError(label)


def reduce_polynomial(p):
    out = list(p)
    while len(out) > 3:
        top = out[-1]
        shift = len(out) - len(MODULUS)
        for j, coefficient in enumerate(MODULUS):
            out[shift + j] -= top * coefficient
        require(out[-1] == 0, "monic polynomial division")
        out.pop()
    return tuple(out + [0] * (3 - len(out)))


def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return reduce_polynomial(out)


def add(p, q):
    return tuple(a + b for a, b in zip(p, q))


def scale(a, p):
    return tuple(a * x for x in p)


def substitute(p, x):
    out = (0, 0, 0)
    for a in reversed(p):
        out = add(multiply(out, x), (a, 0, 0))
    return out


def evaluate(p, x):
    out = 0
    for a in reversed(p):
        out = out * x + a
    return out


def determinant(a):
    """Fraction-free Bareiss determinant, over the integers."""
    a = [list(row) for row in a]
    n = len(a)
    sign, denominator = 1, 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        numerator_pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = a[i][j] * numerator_pivot - a[i][k] * a[k][j]
                require(numerator % denominator == 0, "Bareiss exact division")
                a[i][j] = numerator // denominator
        for i in range(k + 1, n):
            a[i][k] = 0
        denominator = numerator_pivot
    return sign * a[-1][-1]


def transpose(a):
    return list(map(list, zip(*a)))


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def matvec(a, v):
    return [sum(x * y for x, y in zip(row, v)) for row in a]


GRID = list(product(range(3), range(2), range(2)))


def alignment(e):
    def entry(row, col):
        i, a, b = row
        j, c, d = col
        shift = (0, e, 0, -e)[2 * a + b]
        return Fraction((-1) ** (a * c + b * d), 2) if j == (i - shift) % 3 else Fraction(0)
    return [[entry(row, col) for col in GRID] for row in GRID]


def geometry():
    plus, minus = alignment(1), alignment(-1)
    identity = [[int(i == j) for j in range(12)] for i in range(12)]
    require(matmul(plus, transpose(plus)) == identity, "plus alignment orthogonal")
    require(matmul(minus, transpose(minus)) == identity, "minus alignment orthogonal")
    transfer = matmul(transpose(minus), plus)
    # Independently expand the manuscript's compact Kronecker-sum formula.
    characters = [[1, 1, 1, 1], [1, 1, -1, -1],
                  [1, -1, 1, -1], [1, -1, -1, 1]]
    projections = [
        [[Fraction(sum(characters[k][i] * characters[k][j] for k in ks), 4)
          for j in range(4)] for i in range(4)]
        for ks in [(0, 1), (2,), (3,)]
    ]
    closed_formula = [
        [sum(projections[shift][2*a+b][2*c+d]
             for shift in range(3) if j == (i+shift) % 3)
         for j, c, d in GRID]
        for i, a, b in GRID
    ]
    require(transfer == closed_formula, "printed rational orthogonal-map formula")
    require(matmul(transpose(transfer), transfer) == identity, "ambient isometry")
    require(matmul(matmul(transfer, transfer), transfer) == identity, "isometry has order dividing three")
    require(transfer != identity, "isometry has exact order three")
    require(matvec(transfer, [1] * 12) == [1] * 12, "zero-sum hyperplane preserved")
    # Test every basis vector of each of the four character spaces.
    for character in range(4):
        for seed in range(3):
            vectors = []
            for e in [1, -1]:
                values = []
                for i, a, b in GRID:
                    if character == 0:
                        offset, sign = 0, 1
                    else:
                        k = character - 1
                        offset = e * k
                        sign = (-1) ** ((a, b, (a + b) % 2)[k])
                    values.append(sign * int((i + offset) % 3 == seed))
                vectors.append(values)
            require(matvec(transfer, vectors[0]) == vectors[1], "character-space transfer")
    # Reconstruct the factor-four character decomposition as a matrix identity.
    signs = [[1, (-1) ** a, (-1) ** b, (-1) ** (a + b)] for a, b in product(range(2), repeat=2)]
    require(matmul(signs, transpose(signs)) == [[4 * int(i == j) for j in range(4)] for i in range(4)], "fourfold norm decomposition")
    numerator = [[int(4 * x) for x in row] for row in transfer]
    require(all(Fraction(x, 4) == y for row, original in zip(numerator, transfer) for x, y in zip(row, original)), "rational isometry denominator")
    return {"coordinate_order": [list(x) for x in GRID], "denominator": 4, "numerator": numerator, "exact_order": 3, "character_basis_vectors_checked": 12}


def read_data(tex):
    units = []
    current_d = None
    for line in tex.splitlines():
        if "& $(" not in line:
            continue
        fields = [x.strip() for x in line.split("&")]
        if len(fields) != 4:
            continue
        if fields[0]:
            current_d = int(fields[0])
        a = ast.literal_eval(fields[1].strip("$"))
        c = ast.literal_eval(fields[2].strip("$"))
        n = int(re.search(r"\$(-?1)\$", fields[3])[1])
        units.append((current_d, a, c, n))
    require(len(units) == 9, "nine manuscript units")
    pattern = r"(\d+)&(\d+)&(\d+)&(\d+)&(\d+)&\\texttt\{([01]{11})\}"
    pairs = re.findall(pattern + r" & " + pattern, tex)
    require(len(pairs) == 11, "eleven paired manuscript rows")
    rows = {e: [] for e in [1, -1]}
    for pair in pairs:
        for j, e in enumerate([1, -1]):
            block = pair[6*j:6*j+6]
            rows[e].append((*map(int, block[:5]), block[5]))
    return units, rows


def arithmetic(tex):
    units, rows = read_data(tex)
    endpoint_values = [evaluate(MODULUS, x) for x in [-2, -1, 0, 1, 2]]
    require(endpoint_values == [-1, 1, -1, -1, 7], "three real root intervals and rational-root exclusions")
    theta = (0, 1, 0)
    conjugates = [theta]
    for _ in range(2):
        conjugates.append(add(multiply(conjugates[-1], conjugates[-1]), (-2, 0, 0)))
    require(add(multiply(conjugates[-1], conjugates[-1]), (-2, 0, 0)) == theta, "cubic automorphism cycle")
    require(all(substitute(MODULUS, t) == (0, 0, 0) for t in conjugates), "three conjugate roots")
    b = [substitute((12, 7, 1), t) for t in conjugates]
    a = [multiply(b[i], b[(i+1) % 3]) for i in range(3)]
    require(a[0] == (47, 71, 43), "displayed a0")
    require(multiply(multiply(b[0], b[1]), b[2]) == (533, 0, 0), "B product")
    for d, A, C, n in units:
        require(add(multiply(A, A), scale(-d, multiply(a[0], multiply(C, C)))) == (4*n, 0, 0), "unit norm equation")
    determinants = {}
    for e in [1, -1]:
        matrix = []
        for p, x, r, s, t, word in rows[e]:
            require(p % 4 == 1 and all(p % q for q in range(2, isqrt(p)+1)), "odd prime killing sign")
            require(evaluate(MODULUS, x) % p == 0 and (3*x*x+2*x-2) % p != 0, "simple cubic root")
            xs = [evaluate(c, x) % p for c in conjugates]
            aa = [evaluate(c, x) % p for c in a]
            for j, root in enumerate([r, s, t]):
                require(root % p != 0 and root*root % p == [3,29,87][j]*aa[(e*j) % 3] % p, "compatible radical")
            require(r*s*t % p == 87*533 % p, "third-root sign")
            residues = xs[:2]
            for j, (d, A, C, _) in enumerate(units):
                k = j // 3
                residues.append((evaluate(A, xs[(e*k) % 3]) + [r,s,t][k]*evaluate(C, xs[(e*k) % 3])) * pow(2,-1,p) % p)
            squares = {y*y % p for y in range(1, p)}
            require(all(z % p for z in residues), "all residue units nonzero")
            bits = [int(z % p not in squares) for z in residues]
            require("".join(map(str,bits)) == word, "manuscript character row")
            matrix.append(bits)
        det = determinant(matrix)
        require(det % 2 == 1, "odd integer determinant proves full binary rank")
        require(det == {1: 5, -1: -23}[e], "printed integer determinant")
        determinants[str(e)] = det
    return {"relative_norm_identities": 9, "residue_rows": 22, "binary_matrix_integer_determinants": determinants,
            "cubic_root_intervals": [[-2,-1],[-1,0],[1,2]]}


def main():
    tex = (ROOT / "paper.tex").read_text(encoding="utf-8")
    evidence = {"arithmetic": arithmetic(tex), "geometry": geometry()}
    expected = ROOT / "orthogonal_map.json"
    if expected.exists():
        require(evidence["geometry"] == json.loads(expected.read_text()), "recorded explicit orthogonal map")
    print(json.dumps({"status": "PASS", **evidence["arithmetic"], "orthogonal_map": "exact rational 12 by 12", "character_basis_vectors_checked": 12}, sort_keys=True))
    return evidence


if __name__ == "__main__":
    main()
