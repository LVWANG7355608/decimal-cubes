# Infinitely many decimal cubes omitting zero and one

[Read the paper (PDF)](decimal-cubes.pdf) · [LaTeX source](decimal-cubes.tex)

Start with `u(0) = 899` and set `u(n+1) = 10^(4·2^n) u(n) − 1`. Every cube in this family begins with 726, has exactly `12·2^n − 3` decimal digits, and has least digit 2. The first two examples are

```text
    899³ = 726572699
8989999³ = 726572456539726969999
```

The note proves the claim for every index and discusses M. F. Hasler’s earlier observations about consecutive cubes with disjoint digit sets. [Israel’s question (OEIS A333206)](https://oeis.org/A333206) · [Hasler’s comments (OEIS A030290)](https://oeis.org/A030290)

Run `python verify.py` to compare exact decimal multiplication against the block formula for indices 0 through 17. The largest cube checked has 1,572,861 digits. The script uses the Python standard library.
