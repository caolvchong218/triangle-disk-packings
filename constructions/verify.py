#!/usr/bin/env python3
"""Check triangle-in-circle Packing Arena records and submissions, offline.

    python -IB verify.py path1.json path2.json ...

The checked radius is certificate.side / certificate.unit.  This program
checks the geometry, not discovery credits, optimality, or a conjectured
exact value attached to rounded coordinates.  It uses only the standard
library.  Coordinates and half-angle tangents belong to Q(sqrt(3)).
A positive radius with square in this field also works.

Conventions: https://github.com/Darkstorme697/PackingArena-Verify/blob/main/FORMAT.md
"""
from __future__ import annotations

import json
import re
import sys
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, lcm
from pathlib import Path


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def nonnegative(a, b):
    """Decide a + b*sqrt(3) >= 0. Only square quantities of like sign."""
    if a >= 0:
        return b >= 0 or a * a >= 3 * b * b
    return b > 0 and 3 * b * b >= a * a


def rational_root(x):
    if x < 0:
        return None
    r = F(isqrt(x.numerator), isqrt(x.denominator))
    return r if r * r == x else None


@dataclass(frozen=True)
class Q3:
    a: F
    b: F = F(0)

    def __neg__(self):
        return Q3(-self.a, -self.b)

    def __add__(self, y):
        return Q3(self.a + y.a, self.b + y.b)

    def __sub__(self, y):
        return self + (-y)

    def __mul__(self, y):
        return Q3(self.a * y.a + 3 * self.b * y.b, self.a * y.b + self.b * y.a)

    def __truediv__(self, y):
        den = y.a * y.a - 3 * y.b * y.b
        require(den != 0, "division by zero")
        return self * Q3(y.a / den, -y.b / den)

    def ge0(self):
        return nonnegative(self.a, self.b)

    def positive(self):
        return self != ZERO and self.ge0()

    def root(self):
        """Find the nonnegative root in Q(sqrt(3)), if it exists."""
        require(self.ge0(), "negative square root argument")
        norm = rational_root(self.a * self.a - 3 * self.b * self.b)
        if norm is not None:
            for d in (norm, -norm):
                x = rational_root((self.a + d) / 2)
                y = rational_root((self.a - d) / 6)
                if x is not None and y is not None:
                    z = Q3(x, -y if self.b < 0 else y)
                    if z * z == self:
                        return z if z.ge0() else -z
        raise ValueError("square root outside Q(sqrt(3))")


ZERO, ONE, TWO, THREE = (Q3(F(i)) for i in range(4))
SQRT3 = Q3(F(0), F(1))
DECIMAL = re.compile(r"(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)")
TOKEN = re.compile(r"\s*(sqrt|[()+*/-]|[0-9]+(?:\.[0-9]*)?|\.[0-9]+)")


def parse(text):
    """Parse the numeric subset +, -, *, /, sqrt, parentheses. Never use eval."""
    require(isinstance(text, str) and 0 < len(text) <= 200, "expected a number string of length 1..200")
    text = text.strip()
    if DECIMAL.fullmatch(text):
        return Q3(F(text))
    tokens = []
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        require(m is not None, f"invalid numeric expression {text!r}")
        tokens.append(m.group(1))
        pos = m.end()
    tokens.append(None)
    index = 0

    def take():
        nonlocal index
        t = tokens[index]
        require(t is not None, f"unexpected end of {text!r}")
        index += 1
        return t

    def atom():
        t = take()
        if t in ("+", "-"):
            x = atom()
            return x if t == "+" else ("-", ZERO, x)
        if t in ("(", "sqrt"):
            if t == "sqrt":
                require(take() == "(", "expected '(' after sqrt")
            x = expr()
            require(take() == ")", "missing ')'")
            return x if t == "(" else ("sqrt", x, None)
        require(DECIMAL.fullmatch(t), f"expected number, got {t!r}")
        return Q3(F(t))

    def term():
        x = atom()
        while tokens[index] in ("*", "/"):
            x = (take(), x, atom())
        return x

    def expr():
        x = term()
        while tokens[index] in ("+", "-"):
            x = (take(), x, term())
        return x

    result = expr()
    require(tokens[index] is None, f"unexpected token in {text!r}")
    return result


def evaluate(node):
    if isinstance(node, Q3):
        return node
    op, left, right = node
    x = evaluate(left)
    if op == "sqrt":
        return x.root()
    y = evaluate(right)
    return {"+": Q3.__add__, "-": Q3.__sub__, "*": Q3.__mul__, "/": Q3.__truediv__}[op](x, y)


def number(text):
    return evaluate(parse(text))


def positive_square(node):
    """A circular container may have e.g. side sqrt(7/3) outside the field."""
    if not isinstance(node, Q3):
        op, left, right = node
        if op == "sqrt":
            value = evaluate(left)
            require(value.positive(), "radius must be positive")
            return value
        if op in ("*", "/"):
            a, b = positive_square(left), positive_square(right)
            return a * b if op == "*" else a / b
    value = evaluate(node)
    require(value.positive(), "radius must be positive")
    return value * value


def squared(point):
    """Squared norm of (a+b√3, c+d√3), returned as two integers."""
    a, b, c, d = point
    return a*a + c*c + 3*(b*b + d*d), 2*(a*b + c*d)


def difference(p, q):
    return tuple(x - y for x, y in zip(p, q))


@dataclass
class Triangle:
    den: int
    center: tuple
    vertices: list


def triangle(placement, unit, radius_sq, index):
    require(isinstance(placement, dict), f"placement {index}: expected an object")
    require(not (placement.keys() - {"x", "y", "turn", "quarter"}), f"placement {index}: unknown keys")
    x = number(placement["x"]) / unit
    y = number(placement["y"]) / unit
    t = number(placement.get("turn", "0"))
    q = placement.get("quarter", 0)
    require(type(q) is int and 0 <= q <= 3, f"placement {index}: invalid quarter")

    # Counterclockwise angle q*pi/2 + 2*atan(t).  The reference triangle
    # has one corner on +x and the opposite side parallel to the y-axis.
    cos = (ONE - t*t) / (ONE + t*t)
    sin = (TWO*t) / (ONE + t*t)
    for _ in range(q):
        cos, sin = -sin, cos
    require(cos*cos + sin*sin == ONE, f"placement {index}: rotation is not unit")
    w, h = SQRT3 / (TWO*THREE), ONE / TWO
    pts = [(x, y)]
    for u, v in ((TWO*w, ZERO), (-w, h), (-w, -h)):
        pts.append((x + cos*u - sin*v, y + sin*u + cos*v))

    # Give each triangle its own positive common denominator.  All pair
    # tests below then use only integer addition, multiplication and order.
    den = lcm(*(k.denominator for p in pts for z in p for k in (z.a, z.b)))
    center, *vertices = [tuple(k.numerator * (den // k.denominator)
                               for z in p for k in (z.a, z.b)) for p in pts]
    den_sq = den * den
    for p, r in combinations(vertices, 2):
        require(squared(difference(p, r)) == (den_sq, 0), f"placement {index}: edge length differs from one")
    for j, p in enumerate(vertices, 1):
        a, b = squared(p)
        require(nonnegative(radius_sq.a*den_sq - a, radius_sq.b*den_sq - b),
                f"placement {index}, vertex {j}: outside radius")
    return Triangle(den, center, vertices)


def outside_edge(p, q, v, scale, other_scale):
    """Whether v is on or to the right of the directed edge p -> q."""
    a, b, c, d = difference(q, p)
    x, y, z, w = (u*scale - t*other_scale for u, t in zip(v, p))
    # Negative of the cross product, scaled by scale^2 * other_scale.
    return nonnegative(c*x + 3*d*y - a*z - 3*b*w, c*y + d*x - a*w - b*z)


def apart(p, q):
    # Circumdisks of radius 1/sqrt(3) have disjoint interiors.
    diff = tuple(a*q.den - b*p.den for a, b in zip(p.center, q.center))
    a, b = squared(diff)
    if nonnegative(3*a - 4*(p.den*q.den)**2, 3*b):
        return True
    # Both triples are counterclockwise by construction. Disjoint open
    # interiors are equivalent to weak separation by a side of one triangle.
    for owner, other in ((p, q), (q, p)):
        for j in range(3):
            u, v = owner.vertices[j], owner.vertices[(j + 1) % 3]
            if all(outside_edge(u, v, z, owner.den, other.den) for z in other.vertices):
                return True
    return False


def verify(data):
    require(isinstance(data, dict), "expected a JSON object")
    case = data["case"]
    require(isinstance(case, dict) and case["piece"] == "triangle" and case["container"] == "circle",
            "expected triangle pieces in a circular container")
    n = case["n"]
    require(type(n) is int and n >= 1, "n must be a positive integer")
    fmt = data["format"]
    if fmt == "packing-arena-record-1":
        best = data["best"]
        cert = best["certificate"]
        value = best["value"]
        require(isinstance(value, str) and value and not value.endswith("+"),
                "record lacks a numeric best.value")
    elif fmt == "packing-arena-submission-1":
        cert = data["certificate"]
        value = None
    else:
        raise ValueError("expected a Packing Arena record or submission")
    require(isinstance(cert, dict), "expected a certificate object")
    require(cert.get("field", "Q") in ("Q", "Q(sqrt3)"), "unsupported field")
    placements = cert["placements"]
    require(isinstance(placements, list) and len(placements) == n, "wrong number of placements")
    scale = cert.get("unit", "1")
    unit = number(scale)
    require((unit - Q3(F(1, 10**6))).ge0(), "unit must be at least 0.000001")
    side = cert["side"]
    radius_sq = positive_square(parse(side)) / (unit * unit)
    require((Q3(F(10**12)) - radius_sq).ge0(), "radius exceeds 10^6 unit lengths")
    radius = side if unit == ONE else f"({side})/({scale})"
    extra = ""
    if value is not None:
        # The arena permits an exact conjectural best.value and slightly
        # larger rounded placements. Never claim those prove best.value.
        if "." in value:
            require(positive_square(parse(value)) == radius_sq,
                    "decimal best.value differs from the certified radius")
        elif value != side or unit != ONE:
            extra = " [certificate radius only; exact best.value not certified]"
    triangles = []
    for i, placement in enumerate(placements, 1):
        triangles.append(triangle(placement, unit, radius_sq, i))
    for i, j in combinations(range(n), 2):
        require(apart(triangles[i], triangles[j]), f"placements {i+1} and {j+1}: overlapping interiors")
    return f"n={n}, R={radius}, {3*n} edges, {3*n} vertices, {n*(n-1)//2} pairs{extra}"


def unique_object(items):
    obj = {}
    for k, v in items:
        require(k not in obj, f"duplicate JSON key {k!r}")
        obj[k] = v
    return obj


def invalid_constant(s):
    raise ValueError(f"invalid JSON constant {s!r}")


def main(paths):
    if not paths:
        print("usage: python -IB verify.py path1.json [path2.json ...]  (- reads stdin)", file=sys.stderr)
        return 2
    result = 0
    for name in paths:
        try:
            raw = sys.stdin.buffer.read() if name == "-" else Path(name).read_bytes()
            doc = json.loads(raw, object_pairs_hook=unique_object, parse_constant=invalid_constant)
            print(f"OK {name}: {verify(doc)}", flush=True)
        except (OSError, ValueError, TypeError, KeyError, ArithmeticError, RecursionError) as exc:
            print(f"FAIL {name}: {exc}", file=sys.stderr, flush=True)
            result = 1
    return result


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
