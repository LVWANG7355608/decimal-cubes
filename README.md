# Infinite families of cubes with least decimal digit 2 or 3

This repository gives two explicit constructions, one for each minimum digit. Both families contain infinitely many distinct cubes.

## Cubes with least digit 2 (OEIS A333206)

[Read the paper (PDF)](decimal-cubes.pdf) · [LaTeX source](decimal-cubes.tex) · [Lean proof](DecimalCubes.lean)

Start with `u(0) = 899` and set `u(n+1) = 10^(4·2^n) u(n) − 1`. Every cube in this family begins with 726, has exactly `12·2^n − 3` decimal digits, and has least digit 2. The first two examples are

```text
    899³ = 726572699
8989999³ = 726572456539726969999
```

The note proves the claim for every index and discusses M. F. Hasler’s earlier observations about consecutive cubes with disjoint digit sets. [Israel’s question (OEIS A333206)](https://oeis.org/A333206) · [Hasler’s comments (OEIS A030290)](https://oeis.org/A030290)

### Formal verification

The proof uses Lean 4.36.0 and mathlib v4.36.0. From the repository root, with Elan installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

All names below are in the `DecimalCubes` namespace. The development uses mathlib's `Nat.digits 10`, which lists digits from least to most significant.

| Declaration | Statement |
| --- | --- |
| `decimal_expansion`, `digit_count` | The cube starts with 726, ends with 99 and has exactly `12·2^n − 3` digits. Every intervening digit is at least 2. |
| `least_digit` | For every index, the minimum of the actual decimal digit list of the cube is exactly 2. |
| `oeis_A333206`, `infinitely_many_roots` | There are arbitrarily large roots with least cube digit greater than 1, and infinitely many with least cube digit exactly 2. |
| `infinitely_many_cubes` | The set of perfect cubes whose decimal digit lists contain neither 0 nor 1 is infinite. |
| `non_nines_exact` | The number of digits other than 9 in the nth cube equals `(n³ + 9n² + 38n + 42)/6`. |

The 20 symbols in the proof encode the coefficient counts and boundary markers of the paper. Doubling the exponent range replaces each symbol by two children. An identity over an arbitrary integer radix certifies the value of every expanded word. Specializing to radix 10000 identifies the resulting blocks with 100 times the cube, and decimal concatenation removes the final two zeros. [Theorem statements and axiom audit](Audit.lean)

### Numerical check

Run `python verify.py` to compare exact decimal multiplication against the block formula for indices 0 through 17. The largest cube checked has 1,572,861 digits. The script uses the Python standard library.

## Cubes with least digit 3 (OEIS A291642)

Starting from `v(0) = 157897999999` and taking `v(n+1) = 10^(12·2^n) v(n) − 1` gives infinitely many distinct cubes with least decimal digit exactly 3. Every cube in this family starts with 3936677946359996 and has `36·2^n − 2` digits. In particular, [OEIS A291642](https://oeis.org/A291642) is infinite.

The [proof note](minimum-three.md) gives the signed coefficients and the complete borrow calculation. Run `node verify-minimum-three.mjs` to check the first 16 cubes against the block formula using exact integer arithmetic.

The [Lean proof](DecimalCubes.lean#L504) uses the same certified subdivision with twelve-digit blocks. Its theorems are in the `DecimalCubes.MinimumThree` namespace.

| Declaration | Statement |
| --- | --- |
| `decimal_expansion`, `digit_count` | Every cube starts with 3936677946359996, ends in six nines and has exactly `36·2^n − 2` digits. Every intervening digit is at least 3. |
| `least_digit` | Every cube has least decimal digit exactly 3. |
| `oeis_A291642` | The set of roots whose cubes have least decimal digit 3 is infinite. |
| `infinitely_many_cubes` | The set of distinct cubes with least decimal digit 3 is infinite. |

The same [build commands](#formal-verification) check both constructions. [Audit.lean](Audit.lean) prints the theorem statements and their axiom dependencies.
