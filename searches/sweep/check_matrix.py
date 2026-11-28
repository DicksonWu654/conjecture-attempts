import functools
import math
import sys
from fractions import Fraction


@functools.cache
def prime(n):
    return n > 1 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def singular(n):
    rows = [[Fraction(prime(i * i + j * j)) for j in range(1, n + 1)] for i in range(1, n + 1)]
    for k in range(n):
        pivot = next((i for i in range(k, n) if rows[i][k]), None)
        if pivot is None:
            return True
        rows[k], rows[pivot] = rows[pivot], rows[k]
        leading = rows[k][k]
        for i in range(k + 1, n):
            if rows[i][k]:
                ratio = rows[i][k] / leading
                for j in range(k + 1, n):
                    if rows[k][j]:
                        rows[i][j] -= ratio * rows[k][j]
    return False


first, last = map(int, sys.argv[1:])
zeros = [n for n in range(first, last + 1) if singular(n)]
print(f"full matrix exact rational elimination n={first}..{last} singular={zeros}")
