import sys


def least(n):
    if n == 0:
        return "0"
    mask = (1 << n) - 1
    sums = [1]
    powers = []
    power = 1 % n
    while True:
        powers.append(power)
        target = -power % n
        if sums[-1] & (1 << target):
            break
        previous = sums[-1]
        sums.append(previous | (((previous << power) | (previous >> (n - power))) & mask))
        power = 10 * power % n

    digits = ["1"]
    for position in range(len(powers) - 2, -1, -1):
        if sums[position] & (1 << target):
            digits.append("0")
        else:
            digits.append("1")
            target = (target - powers[position]) % n
    assert target == 0
    value = "".join(digits)
    assert int(value) % n == 0
    return value


if __name__ == "__main__":
    for argument in sys.argv[1:]:
        n = int(argument)
        result = least(n)
        print(f"n={n} digits={len(result)} a={result}")
