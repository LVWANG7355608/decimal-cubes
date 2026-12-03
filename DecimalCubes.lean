module

public import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

/-!
# Decimal cubes omitting zero and one

The proof uses dyadic subdivision of the signed block expansion. A word lists
base-10000 blocks from least to most significant. A symbol records the two
adjacent power-of-two indicators, the pair and triple multiplicities, and
boundary markers. Subdivision sends one symbol to two symbols. We certify
the finite table by algebra over an arbitrary integer radix, and identify
the resulting numeral with the cube of the specified root.
-/

@[expose] public section

namespace DecimalCubes

/-- The roots in the construction. -/
def root : ℕ → ℕ
  | 0 => 899
  | n + 1 => root n * 10 ^ (4 * 2 ^ n) - 1

private abbrev Sym := Fin 20

/-- Linear statistics of a block word: total weight, two adjacent single
counts, two adjacent pair counts, a triple count, and three boundary flags. -/
@[ext] private structure V where
  mass : ℤ
  p : ℤ
  q : ℤ
  a : ℤ
  d : ℤ
  b : ℤ
  first : ℤ
  second : ℤ
  last : ℤ
  deriving DecidableEq

/-- For position h the entries after the mass are P(h), P(h-1), A(h),
A(h-1), B(h), and indicators for h=1, h=2, h=3L. Here P indicates
powers of two up to L, and A and B count ordered pairs and triples.
These interpretations motivate the certificate; its correctness follows
from the polynomial identity below, independently of the enumeration. -/
private def coeff : Sym → V :=
  ![⟨1, 1, 0, 0, 0, 0, 1, 0, 0⟩,
    ⟨1, 0, 1, 1, 0, 0, 0, 1, 0⟩,
    ⟨1, 0, 0, 0, 1, 1, 0, 0, 1⟩,
    ⟨1, 1, 1, 1, 0, 0, 0, 1, 0⟩,
    ⟨1, 0, 0, 1, 2, 3, 0, 0, 0⟩,
    ⟨1, 0, 1, 2, 1, 1, 0, 0, 0⟩,
    ⟨1, 0, 0, 0, 0, 1, 0, 0, 1⟩,
    ⟨1, 0, 0, 0, 1, 3, 0, 0, 0⟩,
    ⟨1, 1, 0, 1, 2, 3, 0, 0, 0⟩,
    ⟨1, 0, 0, 1, 0, 3, 0, 0, 0⟩,
    ⟨1, 0, 0, 0, 2, 6, 0, 0, 0⟩,
    ⟨1, 0, 0, 2, 2, 4, 0, 0, 0⟩,
    ⟨1, 0, 1, 2, 1, 3, 0, 0, 0⟩,
    ⟨1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
    ⟨1, 0, 0, 0, 0, 3, 0, 0, 0⟩,
    ⟨1, 1, 0, 1, 0, 3, 0, 0, 0⟩,
    ⟨1, 0, 0, 0, 0, 6, 0, 0, 0⟩,
    ⟨1, 0, 0, 2, 0, 4, 0, 0, 0⟩,
    ⟨1, 0, 0, 2, 2, 6, 0, 0, 0⟩,
    ⟨1, 0, 0, 2, 0, 6, 0, 0, 0⟩]

private def evenChild : Sym → Sym := ![3, 4, 6, 8, 9, 11, 6, 14, 15, 9, 16, 17, 18, 13, 14, 15, 16, 17, 19, 19]
private def oddChild : Sym → Sym := ![0, 5, 7, 5, 10, 12, 13, 7, 10, 13, 10, 10, 12, 13, 13, 13, 13, 13, 10, 13]
private def block : Sym → ℕ :=
  ![726, 5726, 9900, 5724, 9726, 5653, 9900, 9699, 9724, 9726, 9399, 9653, 5453, 9999, 9699, 9724, 9399, 9653, 9453, 9453]

private def V.even (v : V) : V :=
  ⟨v.mass, v.p, v.first, v.a + v.first, 2*v.q, v.b + 3*v.q,
   0, v.first, v.last⟩
private def V.odd (v : V) : V :=
  ⟨v.mass, v.first, v.q, 2*v.q, v.d + v.second, 3*v.d + v.second,
   v.first, 0, 0⟩
private def V.read (v : V) : ℤ :=
  9999*v.mass - 4300*v.q - 2*v.p + 27*v.a - 100*v.b - 9271*v.first + v.last

private theorem certEven : ∀ s : Sym, coeff (evenChild s) = (coeff s).even := by decide
private theorem certOdd : ∀ s : Sym, coeff (oddChild s) = (coeff s).odd := by decide
private theorem certBlock : ∀ s : Sym, (block s : ℤ) = (coeff s).read := by decide

private def zeroV : V := ⟨0,0,0,0,0,0,0,0,0⟩
private def mix (x : V) (y : ℤ) (z : V) : V :=
  ⟨x.mass + y*z.mass,
   x.p + y*z.p,
   x.q + y*z.q,
   x.a + y*z.a,
   x.d + y*z.d,
   x.b + y*z.b,
   x.first + y*z.first,
   x.second + y*z.second,
   x.last + y*z.last⟩

private def expand : List Sym → List Sym
  | [] => []
  | s :: w => evenChild s :: oddChild s :: expand w

private def word : ℕ → List Sym
  | 0 => [2, 1, 0]
  | n+1 => expand (word n)

private def weight (y : ℤ) : List Sym → V
  | [] => zeroV
  | s :: w => mix (coeff s) y (weight y w)

private theorem weight_expand (w : List Sym) (y : ℤ) :
    weight y (expand w) =
      mix (weight (y*y) w).even y (weight (y*y) w).odd := by
  induction w with
  | nil => ext <;> simp [expand, weight, zeroV, mix, V.even, V.odd]
  | cons s w ih =>
    simp only [expand, weight, certEven, certOdd, ih]
    ext <;> simp only [mix, V.even, V.odd] <;> ring

/-- K is y^(2^n-1). U is the reversed indicator polynomial of the
powers of two up to 2^n. The recursive definitions avoid subtraction
in exponents. -/
private def K : ℕ → ℤ → ℤ
  | 0, _ => 1
  | n+1, y => y^(2^n) * K n y
private def U : ℕ → ℤ → ℤ
  | 0, _ => 1
  | n+1, y => y^(2^n) * U n y + 1
private def G : ℕ → ℤ → ℤ
  | 0, y => 1+y+y^2
  | n+1, y => (1+y)*G n (y*y)

private theorem powers (n : ℕ) (y : ℤ) :
    y^(2^(n+1)) = (y*y)^(2^n) := by
  rw [show 2^(n+1) = 2 * 2^n by ring, pow_mul, pow_two]

private theorem dilate (n : ℕ) (y : ℤ) :
    K (n+1) y = y*K n (y*y) ∧ U (n+1) y = y*K n (y*y) + U n (y*y) := by
  induction n generalizing y with
  | zero => simp [K, U]
  | succ n ih =>
    obtain ⟨hk, hu⟩ := ih y
    constructor
    · change y^(2^(n+1)) * K (n+1) y = y * ((y*y)^(2^n) * K n (y*y))
      rw [hk, powers]; ring
    · change y^(2^(n+1)) * U (n+1) y + 1 =
        y * ((y*y)^(2^n) * K n (y*y)) + ((y*y)^(2^n) * U n (y*y) + 1)
      rw [hu, powers]; ring

private theorem geom (n : ℕ) (y : ℤ) :
    (y-1)*G n y = (y*K n y)^3 - 1 := by
  induction n generalizing y with
  | zero => simp [G, K]; ring
  | succ n ih =>
    rw [G, (dilate n y).1]
    linear_combination ih (y*y)

private def expected (g k u y : ℤ) : V :=
  ⟨g, y^2*k^2*u, y*k^2*u, y*k*u^2, k*u^2, u^3,
   y^2*k^3, y*k^3, 1⟩

private theorem weight_word (n : ℕ) (y : ℤ) :
    weight y (word n) = expected (G n y) (K n y) (U n y) y := by
  induction n generalizing y with
  | zero =>
    ext <;> simp [word, weight, mix, coeff, zeroV, expected, G, K, U,
      Matrix.cons_val_zero] <;> ring
  | succ n ih =>
    rw [word, weight_expand, ih, G, (dilate n y).1, (dilate n y).2]
    ext <;> simp only [mix, V.even, V.odd, expected] <;> ring

private theorem numeral (w : List Sym) :
    (Nat.ofDigits 10000 (w.map block) : ℕ) = ((weight 10000 w).read : ℤ) := by
  induction w with
  | nil => decide
  | cons s w ih =>
    simp only [List.map_cons, Nat.ofDigits_cons, Nat.cast_add, Nat.cast_mul] at *
    rw [ih, certBlock]
    simp [weight, mix, V.read]
    ring

private theorem root_pos (n : ℕ) : 0 < root n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 1 < 10^(4*2^n) := Nat.one_lt_pow (by positivity) (by decide)
    have hm := Nat.mul_le_mul_right (10^(4*2^n)) ih
    simp only [root]; omega

private theorem root_value (n : ℕ) :
    (root n : ℤ) = 900*K n 10000 - U n 10000 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < root n * 10^(4*2^n) := Nat.mul_pos (root_pos n) (by positivity)
    rw [root, Nat.cast_sub (by omega : 1 ≤ root n * 10^(4*2^n))]
    push_cast
    rw [ih, K, U, pow_mul]
    ring

private theorem cube_word (n : ℕ) :
    Nat.ofDigits 10000 ((word n).map block) = 100 * root n ^ 3 := by
  have h := numeral (word n)
  rw [weight_word] at h
  have g := geom n 10000
  have H : ((Nat.ofDigits 10000 ((word n).map block) : ℕ) : ℤ) =
      100 * (root n : ℤ)^3 := by
    rw [h, root_value]
    simp only [expected, V.read]
    linear_combination g
  exact_mod_cast H

/-! ## Concatenation of the decimal blocks -/

private abbrev internal (s : Sym) := s ≠ 0 ∧ s ≠ 2 ∧ s ≠ 6
private theorem child_internal : ∀ s : Sym, internal s →
    internal (evenChild s) ∧ internal (oddChild s) := by decide
private theorem block_digits : ∀ s : Sym, internal s →
    (Nat.digits 10 (block s)).length = 4 ∧
      ∀ d ∈ Nat.digits 10 (block s), 2 ≤ d := by decide

private theorem expand_append (v w : List Sym) :
    expand (v ++ w) = expand v ++ expand w := by
  induction v with
  | nil => rfl
  | cons s v ih => simp [expand, ih]

private theorem expand_internal {w : List Sym} (h : ∀ s ∈ w, internal s) :
    ∀ s ∈ expand w, internal s := by
  induction w with
  | nil => simp [expand]
  | cons t w ih =>
    have hc := child_internal t (h t (by simp))
    simp only [expand, List.mem_cons, forall_eq_or_imp]
    exact ⟨hc.1, hc.2, ih (fun s hs => h s (by simp [hs]))⟩

private theorem frame (n : ℕ) : ∃ (e : Sym) (w : List Sym),
    (e = 2 ∨ e = 6) ∧ (∀ s ∈ w, internal s) ∧ word n = e :: (w ++ [0]) := by
  induction n with
  | zero => exact ⟨2, [1], Or.inl rfl, by decide, rfl⟩
  | succ n ih =>
    obtain ⟨e,w,he,hw,hn⟩ := ih
    refine ⟨evenChild e, oddChild e :: (expand w ++ [evenChild 0]), ?_, ?_, ?_⟩
    · rcases he with rfl | rfl <;> decide
    · have ho : internal (oddChild e) := by rcases he with rfl | rfl <;> decide
      intro s hs
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | hs | rfl
      · exact ho
      · exact expand_internal hw s hs
      · decide
    · simp [word, hn, expand_append, expand, List.append_assoc]
      rfl

private theorem length_expand (w : List Sym) : (expand w).length = 2*w.length := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [expand, ih]; omega

private theorem length_word (n : ℕ) : (word n).length = 3*2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word, length_expand, ih, pow_succ]; ring

private theorem middle_digits (w : List Sym) (hw : ∀ s ∈ w, internal s) :
    ∃ ds : List ℕ, ds.length = 4*w.length ∧ (∀ d ∈ ds, 2 ≤ d) ∧
      Nat.digits 10 (Nat.ofDigits 10000 ((w ++ [0]).map block)) = ds ++ [6,2,7] := by
  induction w with
  | nil => exact ⟨[], by decide, by simp, by decide⟩
  | cons s w ih =>
    obtain ⟨ds,hl,hd,he⟩ := ih (fun t ht => hw t (by simp [ht]))
    obtain ⟨hb,hg⟩ := block_digits s (hw s (by simp))
    refine ⟨Nat.digits 10 (block s) ++ ds, ?_, ?_, ?_⟩
    · simp [hb,hl]; omega
    · intro d h; rcases List.mem_append.mp h with h | h
      · exact hg d h
      · exact hd d h
    · let m := Nat.ofDigits 10000 ((w ++ [0]).map block)
      have hh := Nat.digits_append_digits (m := m) (n := block s) (by decide : 0 < 10)
      rw [hb] at hh
      rw [show (10 : ℕ)^4 = 10000 by decide] at hh
      change Nat.digits 10 (block s + 10000 * m) = _
      rw [← hh, List.append_assoc]
      change _ ++ Nat.digits 10 (Nat.ofDigits 10000 ((w ++ [0]).map block)) = _
      rw [he]

/-- Complete digit decomposition, in mathlib's least-significant-first order.
The unrestricted length of the word is quantified by the index n. -/
theorem decimal_expansion (n : ℕ) : ∃ ds : List ℕ,
    Nat.digits 10 (root n ^ 3) = [9,9] ++ ds ++ [6,2,7] ∧
    ds.length + 8 = 12 * 2^n ∧ (∀ d ∈ ds, 2 ≤ d) := by
  obtain ⟨e,w,he,hw,hn⟩ := frame n
  obtain ⟨ds,hl,hd,hds⟩ := middle_digits w hw
  have hc := cube_word n
  rw [hn, List.map_cons, Nat.ofDigits_cons] at hc
  have be : block e = 9900 := by rcases he with rfl | rfl <;> decide
  rw [be] at hc
  let m := Nat.ofDigits 10000 ((w ++ [0]).map block)
  change 9900 + 10000*m = 100 * root n^3 at hc
  have hh : root n^3 = 99 + 100*m := by omega
  have join := Nat.digits_append_digits (m := m) (n := 99) (by decide : 0 < 10)
  have h99 : Nat.digits 10 99 = [9,9] := by decide
  rw [h99] at join
  refine ⟨ds, ?_, ?_, hd⟩
  · rw [hh]
    change Nat.digits 10 (99 + 10^([9,9] : List ℕ).length*m) = _
    rw [← join]
    change _ ++ Nat.digits 10 (Nat.ofDigits 10000 ((w ++ [0]).map block)) = _
    rw [hds, List.append_assoc]
  · have h := length_word n
    rw [hn] at h
    simp only [List.length_cons, List.length_nil, List.length_append] at h
    omega

theorem digit_count (n : ℕ) :
    (Nat.digits 10 (root n ^ 3)).length = 12 * 2^n - 3 := by
  obtain ⟨ds, he, hl, _⟩ := decimal_expansion n
  rw [he]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem least_digit (n : ℕ) : (Nat.digits 10 (root n ^ 3)).min? = some 2 := by
  obtain ⟨ds, he, _, hd⟩ := decimal_expansion n
  rw [he, List.min?_eq_some_iff]
  constructor
  · simp
  · intro d h
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((rfl | rfl) | h) | rfl | rfl | rfl <;> first | decide | exact hd d h

private theorem index_lt_root (n : ℕ) : n < root n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 2 ≤ 10^(4*2^n) := Nat.one_lt_pow (by positivity) (by decide)
    have h := Nat.mul_le_mul_left (root n) hp
    have hbase : 2 ≤ root n := by
      cases n with
      | zero => decide
      | succ n => omega
    simp only [root]
    omega

/-- The OEIS A333206 infinitude question, with an exact least digit of two. -/
theorem infinitely_many_roots :
    Set.Infinite {u : ℕ | (Nat.digits 10 (u^3)).min? = some 2} := by
  apply Set.infinite_of_forall_exists_gt
  intro bound
  exact ⟨root bound, least_digit bound, index_lt_root bound⟩

/-- Infinitely many distinct cubes in decimal omit both zero and one. -/
theorem infinitely_many_cubes :
    Set.Infinite {c : ℕ | (∃ u : ℕ, u^3 = c) ∧ 0 ∉ Nat.digits 10 c ∧ 1 ∉ Nat.digits 10 c} := by
  apply Set.infinite_of_forall_exists_gt
  intro bound
  have h := (List.min?_eq_some_iff.mp (least_digit bound)).2
  have hp := root_pos bound
  have hr := index_lt_root bound
  refine ⟨root bound ^ 3, ⟨⟨root bound,rfl⟩, ?_, ?_⟩, ?_⟩
  · intro h0; have := h 0 h0; omega
  · intro h1; have := h 1 h1; omega
  · calc bound < root bound := hr
         _ ≤ root bound ^ 3 := Nat.le_self_pow (by decide) _

/-- Direct quantifier form for the minimum-digit function in A333206. -/
theorem oeis_A333206 : ∀ M : ℕ, ∃ u ≥ M,
    1 < (Nat.digits 10 (u^3)).min?.getD 0 := by
  intro M
  refine ⟨root M, (index_lt_root M).le, ?_⟩
  rw [least_digit]
  decide

/-! ## Exact count of digits different from nine -/

/-- Number of entries in a digit list that differ from nine. -/
def nonNines (ds : List ℕ) : ℕ := (ds.filter (· != 9)).length

private theorem nonNines_append (a b : List ℕ) :
    nonNines (a ++ b) = nonNines a + nonNines b := by
  simp [nonNines]

private structure Cubic where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

private def Cubic.eval (p : Cubic) (n : ℕ) := ((p.a*n + p.b)*n + p.c)*n + p.d
private def Cubic.shift (p : Cubic) : Cubic :=
  ⟨p.a, 3*p.a+p.b, 3*p.a+2*p.b+p.c, p.a+p.b+p.c+p.d⟩
private def Cubic.add (p q : Cubic) : Cubic :=
  ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩

/-- Six times the contribution of each symbol after n subdivisions.
The two finite checks certify both the constant terms and the shift. -/
private def costPoly : Sym → Cubic :=
  ![⟨1,6,17,18⟩,
    ⟨0,3,15,24⟩,
    ⟨0,0,6,0⟩,
    ⟨0,3,15,24⟩,
    ⟨0,0,6,18⟩,
    ⟨0,3,15,24⟩,
    ⟨0,0,0,0⟩,
    ⟨0,0,6,6⟩,
    ⟨0,0,6,18⟩,
    ⟨0,0,0,18⟩,
    ⟨0,0,6,6⟩,
    ⟨0,0,6,18⟩,
    ⟨0,3,15,24⟩,
    ⟨0,0,0,0⟩,
    ⟨0,0,0,6⟩,
    ⟨0,0,0,18⟩,
    ⟨0,0,0,6⟩,
    ⟨0,0,0,18⟩,
    ⟨0,0,6,18⟩,
    ⟨0,0,0,18⟩]

private theorem cost_shift : ∀ s : Sym, (costPoly s).shift =
    (costPoly (evenChild s)).add (costPoly (oddChild s)) := by decide
private theorem cost_base : ∀ s : Sym, (costPoly s).eval 0 =
    if s = 2 ∨ s = 6 then 0 else 6 * nonNines (Nat.digits 10 (block s)) := by decide

private theorem cost_step (s : Sym) (n : ℕ) : (costPoly s).eval (n+1) =
    (costPoly (evenChild s)).eval n + (costPoly (oddChild s)).eval n := by
  calc
    _ = (costPoly s).shift.eval n := by simp [Cubic.shift, Cubic.eval]; ring
    _ = _ := by rw [cost_shift]; simp [Cubic.add, Cubic.eval]; ring

private def score (n : ℕ) : List Sym → ℕ
  | [] => 0
  | s :: w => (costPoly s).eval n + score n w

private theorem score_expand (n : ℕ) (w : List Sym) :
    score n (expand w) = score (n+1) w := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [expand, score, ih, cost_step, Nat.add_assoc]

private theorem score_word (n k : ℕ) :
    score k (word n) = score (k+n) [2,1,0] := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [word, score_expand, ih, show k + 1 + n = k + (n+1) by omega]

private theorem middle_cost (w : List Sym) (hw : ∀ s ∈ w, internal s) :
    score 0 (w ++ [0]) =
      6 * nonNines (Nat.digits 10 (Nat.ofDigits 10000 ((w ++ [0]).map block))) := by
  induction w with
  | nil => decide
  | cons s w ih =>
    have hi := hw s (by simp)
    obtain ⟨hb,_⟩ := block_digits s hi
    let m := Nat.ofDigits 10000 ((w ++ [0]).map block)
    have hh := Nat.digits_append_digits (m := m) (n := block s) (by decide : 0 < 10)
    rw [hb, show (10 : ℕ)^4 = 10000 by decide] at hh
    change (costPoly s).eval 0 + score 0 (w ++ [0]) =
      6 * nonNines (Nat.digits 10 (block s + 10000*m))
    rw [← hh, nonNines_append, cost_base, ite_eq_right (not_or_intro hi.2.1 hi.2.2),
      ih (fun t ht => hw t (by simp [ht]))]
    dsimp [m]
    omega

/-- Exact form of the manuscript's asymptotic estimate for digits other
than nine. The total number of digits is given by `digit_count`. -/
theorem non_nines_exact (n : ℕ) :
    6 * nonNines (Nat.digits 10 (root n ^ 3)) =
      n^3 + 9*n^2 + 38*n + 42 := by
  obtain ⟨e,w,he,hw,hn⟩ := frame n
  let m := Nat.ofDigits 10000 ((w ++ [0]).map block)
  have hc := cube_word n
  rw [hn, List.map_cons, Nat.ofDigits_cons] at hc
  have be : block e = 9900 := by rcases he with rfl | rfl <;> decide
  rw [be] at hc
  change 9900 + 10000*m = 100*root n^3 at hc
  have hu : root n^3 = 99 + 100*m := by omega
  have h99 : Nat.digits 10 99 = [9,9] := by decide
  have join := Nat.digits_append_digits (m := m) (n := 99) (by decide : 0 < 10)
  rw [h99] at join
  have hz : (costPoly e).eval 0 = 0 := by rcases he with rfl | rfl <;> decide
  have total := score_word n 0
  rw [hn, score, hz, Nat.zero_add, Nat.zero_add, middle_cost w hw] at total
  rw [hu]
  change 6 * nonNines (Nat.digits 10 (99 + 10^([9,9] : List ℕ).length*m)) = _
  rw [← join, nonNines_append, show nonNines [9,9] = 0 by decide, Nat.zero_add]
  change 6 * nonNines (Nat.digits 10 (Nat.ofDigits 10000 ((w ++ [0]).map block))) = _
  rw [total]
  simp [score, costPoly, Cubic.eval]
  ring

end DecimalCubes
