from math import gcd
import sys


def multipliers(q):
    power_two = 1
    a = 0
    while power_two < q:
        factor = power_two
        b = 0
        while factor < q:
            yield factor, max(a, b)
            factor *= 5
            b += 1
        power_two *= 2
        a += 1


def least_folded(m, q, blocks):
    best = None
    for multiple in range(m, m*q + 1, m):
        value = 0
        for digit in str(multiple):
            value = 10 * value + blocks[ord(digit) - ord("0")]
        if best is None or value < best:
            best = value
    assert best % m == 0
    return str(best)


def run(max_q, max_t):
    bases = [10**t for t in range(max_t + 1)]
    bounds = [int("1" * (9*k)) for k in range(1, max_t + 1)]
    blocks = [[(base**c - 1) // (base - 1) for c in range(10)] for base in bases[1:]]
    pairs = 0
    tuples = 0
    failures = 0
    tightest = None
    for q in range(2, max_q + 1):
        if gcd(q, 10) != 1:
            continue
        factors = list(multipliers(q))
        residue = 1
        for t in range(1, max_t + 1):
            residue = 10 * residue % q
            if residue != 1 or t < 7:
                continue
            m = (bases[t] - 1) // q
            cases = [(m * f, h) for f, h in factors if m * f >= 999999]
            if not cases:
                continue
            pairs += 1
            digits = least_folded(m, q, blocks[t-1])
            suffixes = {h: int(digits + "0" * h) for _, h in cases}
            for n, h in cases:
                k = len(str(n))
                if n == bases[k] - 1:
                    k += 1
                value = suffixes[h]
                slack = 9*k - len(digits) - h
                tuples += 1
                if tightest is None or slack < tightest:
                    tightest = slack
                    print(f"min_digit_slack={slack} {t=} {q=} {k=} {n=} a={value}", flush=True)
                if value >= bounds[k-1]:
                    failures += 1
                    print(f"counterexample {t=} {q=} {k=} {n=} a={value}", flush=True)
    print(f"{max_q=} {max_t=} {pairs=} {tuples=} min_digit_slack={tightest} counterexamples={failures}")


if __name__ == "__main__":
    run(*(int(argument) for argument in sys.argv[1:]))
