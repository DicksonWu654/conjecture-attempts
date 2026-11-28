import decimal
import math
import sys


def check(index):
    exponent = 1 << index
    with decimal.localcontext() as context:
        context.prec = exponent * 302 // 1000 + 3
        context.Emax = decimal.MAX_EMAX
        context.traps[decimal.Inexact] = True
        fermat = context.power(decimal.Decimal(2), exponent) + 1
        if context.flags[decimal.Rounded]:
            raise ArithmeticError("rounded decimal computation")
    digits = format(fermat, "f")
    digit_sum = sum(d * digits.count(str(d)) for d in range(1, 10))
    factor = next((d for d in range(2, math.isqrt(digit_sum) + 1) if digit_sum % d == 0), None)
    result = "prime" if factor is None else f"composite={factor}*{digit_sum // factor}"
    print(f"n={index} digits={len(digits)} digit_sum={digit_sum} {result}", flush=True)


for argument in sys.argv[1:]:
    check(int(argument))
