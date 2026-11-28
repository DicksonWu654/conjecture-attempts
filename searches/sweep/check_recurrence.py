import math


def prime_list(bound):
    sieve = bytearray(b"\x01") * (bound + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(bound) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes(1 + (bound - p * p) // p)
    return [p for p, prime in enumerate(sieve) if prime]


def strong_witness(base, composite):
    odd = composite - 1
    squarings = (odd & -odd).bit_length() - 1
    value = pow(base, odd >> squarings, composite)
    if value == 1:
        return False
    for _ in range(squarings):
        if value == composite - 1:
            return False
        value = value * value % composite
    return True


primes = prime_list(8_000_000)
small_prime_product = math.prod(p for p in primes if p < 2_000)
previous = 1
factors = witnesses = 0
unresolved = []
for n in range(2, 1001):
    start = n * (n - 1) // 2 - 1
    current = math.prod(primes[start:start + n]) - previous
    previous = current
    if n == 2:
        continue
    divisor = math.gcd(current, small_prime_product)
    if 1 < divisor < current:
        factors += 1
    elif any(strong_witness(base, current) for base in (2, 3, 5, 7, 11, 13, 17)):
        witnesses += 1
    else:
        unresolved.append(n)
    if n % 100 == 0:
        print(f"through n={n} proper_divisor={factors} strong_witness={witnesses} unresolved={unresolved}", flush=True)
if unresolved:
    raise SystemExit(1)
