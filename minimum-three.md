# Infinitely many cubes with least decimal digit exactly 3

Tianyu Zhang, December 2026

**Theorem.** Let $v_0=157897999999$ and $v_{n+1}=10^{12\cdot2^n}v_n-1$ for $n\ge0$. Every $v_n^3$ begins with $3936677946359996$, has $36\cdot2^n-2$ digits, and has least decimal digit $3$. In particular, [OEIS A291642](https://oeis.org/A291642) is infinite.

The first cube is $157897999999^3=3936677946359996664788473693999999$.

## Signed coefficients

Set $D=10^6$, $X=D^2=10^{12}$, $K=157898$, $L=2^n$, $E=\{2^i:0\le i\le n\}$, and $T=3L-1$. Then

$$
v_n=KD X^{L-1}-\sum_{e\in E}X^{L-e}.
$$

For $L=1$ the right-hand side is $KD-1$. Doubling $L$ multiplies every existing term by $X^L$ and adds the term $-1$, so the formula follows from the recurrence.

Let $A(h)$ and $B(h)$ count the ordered pairs and triples in $E$ with sum $h$, allowing repetitions. The binomial expansion, using $D^2=X$, gives

$$
Dv_n^3=K^3X^T+\sum_{t=1}^T b_tX^{T-t},\qquad
b_t=-3K^2D\,\mathbf{1}_{t\in E}+3K A(t+1)-D B(t+1).
$$

The factor $3KX$ in the pair term shifts its index by one. Explicitly, the contribution of a pair with sum $h$ is $3KD^2X^{3L-1-h}=3KX^{T-(h-1)}$.

## Classifying the coefficients

Write $h=t+1$. For $t=1$, $t=2$ in $E$, and $t\in E$ with $t\ge4$, the pairs $(A(h),B(h))$ are $(1,0)$, $(2,1)$, and $(2,3)$, respectively. In the last case the triple is a permutation of $(1,t/2,t/2)$. Indeed, $t+1$ has two set bits in binary, so a triple must contain a repeated pair. Merging that pair produces one of the two summands $1$ and $t$, and only $t$ can be split.

For $t\notin E$ there are three cases.

- If $A(h)=1$, then $h$ is a power of two with $h\ge4$. The only unordered triple is $(h/2,h/4,h/4)$, so $B(h)=3$.
- If $A(h)=2$, then $h=x+y$ for distinct powers $2\le x<y$ in $E$. The lower bound on $x$ follows from $t\notin E$. The two set bits of $h$ force a repeated pair in every triple. Splitting either $x$ or $y$ into equal halves gives all possibilities. There are $3+1=4$ ordered triples if $y=2x$, and $3+3=6$ otherwise.
- If $A(h)=0$, a triple of distinct powers is determined by the three set bits of $h$ and has six permutations. For a triple with repetitions, merging a repeated pair must yield a power outside $E$, so the pair consists of two copies of $L$. The third summand is then determined. This case has at most two set bits and has three permutations if the third summand is less than $L$, or one if it equals $L$. Thus $B(h)\in\{0,1,3,6\}$, with $B(h)=1$ precisely at $h=3L$.

## Borrow calculation

Put $g=\lceil 3K^2/D\rceil=74796$. For $1\le t\le T$ set $s_t=g$ if $t\in E$ and $s_t=1$ otherwise. Set $s_{T+1}=0$. Define $d_t=b_t+Xs_t-s_{t+1}$. The borrow terms cancel in

$$
(K^3-s_1)X^T+\sum_{t=1}^T d_t X^{T-t}=Dv_n^3.
$$

The following table lists the internal blocks $d_t$ for $1\le t<T$. A dash marks an incompatible choice of $s_{t+1}$.

| Condition on $t$ | $(A(h),B(h))$ | $s_{t+1}=1$ | $s_{t+1}=74796$ |
| --- | --- | ---: | ---: |
| $t=1$ | $(1,0)$ | 664788473693 | 664788398898 |
| $t=2\in E$ | $(2,1)$ | 664787947387 | — |
| $t\in E,\ t\ge4$ | $(2,3)$ | 664785947387 | — |
| $t\notin E$ | $(1,3)$ | 999997473693 | 999997398898 |
| $t\notin E$ | $(2,4)$ | 999996947387 | — |
| $t\notin E$ | $(2,6)$ | 999994947387 | — |
| $t\notin E$ | $(0,0)$ | 999999999999 | — |
| $t\notin E$ | $(0,3)$ | 999996999999 | — |
| $t\notin E$ | $(0,6)$ | 999993999999 | — |

For the last column, $h=t+1$ must belong to $E$. If $h=2$, then $t=1$. If $h\ge4$, then $t$ is odd and greater than $1$, and $(A(h),B(h))=(1,3)$. These are the two filled entries in that column.

Each internal block has twelve digits, all in $\{3,4,5,6,7,8,9\}$. The leading part is $K^3-g=3936677946359996$. At $t=T$, we have $s_T=1$, $s_{T+1}=0$, $A(3L)=0$, and $B(3L)=1$, so the final block is $X-D=999999000000$. The displayed identity gives the ordinary base-$X$ expansion of $Dv_n^3$. Dividing by $D$ removes the last six zeros and leaves $999999$ at the end. The leading part supplies a $3$, and the resulting length is $16+12T-6=36L-2$. These lengths are strictly increasing, proving that the cubes are distinct.

## Verification

The [Lean formalization](DecimalCubes.lean) proves the digit decomposition and the infinitude statements in the `DecimalCubes.MinimumThree` namespace. The [repository instructions](README.md#formal-verification) show how to build the proof and audit its axioms.

Run `node verify-minimum-three.mjs` from the repository root to compare the first 16 cubes with the formula by exact integer arithmetic. The construction and written proof were developed with assistance from OpenAI Codex.
