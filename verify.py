"""Check the closed borrow formula against exact decimal multiplication."""

from collections import Counter
from decimal import Decimal, Inexact, localcontext
from itertools import combinations_with_replacement


def audit(max_index=17):
    root = "899"
    states = set()
    checked = 0
    for n in range(max_index + 1):
        length = 2**n
        last = 3 * length - 1
        powers = [2**j for j in range(n + 1)]
        coefficients = Counter({t: -24300 for t in powers})
        for a, b in combinations_with_replacement(powers, 2):
            coefficients[a + b - 1] += 27 * (1 if a == b else 2)
        for a, b, c in combinations_with_replacement(powers, 3):
            orders = (1, 3, 6)[len({a, b, c}) - 1]
            coefficients[a + b + c - 1] -= 100 * orders

        with localcontext() as ctx:
            ctx.prec = 12 * length + 3
            ctx.Emax = max(ctx.Emax, ctx.prec)
            ctx.traps[Inexact] = True
            value = Decimal(root)
            cube = format(value * value * value, "f")
        assert len(cube) == 12 * length - 3
        assert min(cube) == "2" and cube.startswith("726") and cube.endswith("99")
        scaled = cube + "00"
        borrow = dict.fromkeys(powers, 3)
        for t in range(1, last + 1):
            right = 0 if t == last else borrow.get(t + 1, 1)
            predicted = coefficients[t] + 10000 * borrow.get(t, 1) - right
            start = 3 + 4 * (t - 1)
            assert predicted == int(scaled[start:start + 4]), (n, t)
            states.add((coefficients[t], right, predicted))
            checked += 1
        print(f"n={n}, digits={len(cube)}, all blocks agree")
        # In decimal notation u*10^k - 1 is (u-1) followed by k nines.
        if n < max_index:
            assert root.endswith("9")
            root = root[:-1] + "8" + "9" * (4 * length)
    print(f"{checked} four-digit blocks checked, {len(states)} distinct transitions")
    print(sorted(states))


if __name__ == "__main__":
    audit()
