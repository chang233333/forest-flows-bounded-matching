"""Verify the sharp mixing step on K4 with exact edge marginals."""
from fractions import Fraction as F
from itertools import combinations

edges = tuple(combinations("abcd", 2))
joins = [
    {("a", "b"), ("b", "c"), ("b", "d")},
    {("a", "b"), ("c", "d")},
    {("a", "c"), ("b", "d")},
    {("a", "d"), ("b", "c")},
]
x = {e: F(sum(e in join for join in joins), 4) for e in edges}
z = {e: F(0) if "b" in e else F(1, 2) for e in edges}


def odd_cut_values(point):
    return {v: sum(point[e] for e in edges if v in e) for v in "abcd"}


def mixed(theta):
    return {e: (1-theta)*x[e]+theta*z[e] for e in edges}


assert odd_cut_values(x) == dict(a=1, b=F(3, 2), c=1, d=1)
assert odd_cut_values(z) == dict(a=1, b=0, c=1, d=1)
theta = 2*F(1, 4)/(1+2*F(1, 4))
assert theta == F(1, 3) and min(odd_cut_values(mixed(theta)).values()) == 1
print("Center cut along the segment: (3/2)(1-theta); maximum step: 1/3.")
