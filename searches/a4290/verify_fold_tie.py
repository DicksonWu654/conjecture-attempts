def feasible(n, weights, low, high):
    minimum = [0]
    maximum = [0]
    for weight, lo, hi in zip(weights, low, high):
        minimum.append(minimum[-1] + lo * weight)
        maximum.append(maximum[-1] + hi * weight)

    def check(columns, prefix):
        lower = max(prefix + minimum[columns], 1)
        upper = prefix + maximum[columns]
        if (lower + n - 1) // n > upper // n:
            return False
        if columns == 0:
            return True
        column = columns - 1
        return any(
            check(column, prefix + digit * weights[column])
            for digit in range(low[column], high[column] + 1)
        )

    return check(len(weights), 0)


def capacities(t, length):
    return [max(0, (length + t - 1 - column) // t) for column in range(t)]


def verify(k, t, q):
    boundary = 10**k - 1
    base = 10**t
    n, remainder = divmod(base - 1, q)
    assert remainder == 0 and 0 < n < boundary

    length = 9 * k
    reference = int("1" * length)
    assert reference % boundary == 0
    weights = [10**column for column in range(t)]
    low = [0] * t
    high = capacities(t, length - 1)
    assert max(high) <= 9
    assert not feasible(n, weights, low, high)

    high = capacities(t, length)
    assert max(high) <= 9 and feasible(n, weights, low, high)
    digits = []
    for position in range(length - 1, -1, -1):
        column = position % t
        high[column] -= 1
        if feasible(n, weights, low, high):
            digits.append("0")
        else:
            high[column] += 1
            low[column] += 1
            digits.append("1")

    result = "".join(digits)
    value = int(result)
    assert result[0] == "1" and value % n == 0 and value < reference
    print(f"{k=} {t=} {q=} {n=}")
    print(f"no_positive_multiple_through_digits={length - 1}")
    print(f"least_digits={length} less_than_reference={value < reference}")
    print(f"a(n)={value}")


if __name__ == "__main__":
    verify(32, 34, 103)
    verify(44, 46, 139)
