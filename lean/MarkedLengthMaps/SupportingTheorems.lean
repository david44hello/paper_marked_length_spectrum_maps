-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedLengthMaps.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Supporting algebraic and analytic theorems for Marked Length Spectrum Maps

Unconditional proofs of key algebraic and quantitative steps appearing across the paper:
1. `conformal_defect_orthogonal_decomp` (Theorem `weakconformal`, Section 7):
   exact Hilbert–Schmidt orthogonal decomposition
   `|A - (tr A / n) I|_HS^2 = |A|_HS^2 - (tr A)^2 / n ≥ 0`, with equality iff `A = (tr A / n) I`.
2. `convex_speed_pow_lower` (Theorem `canonicalmap` & `firstpower`, Sections 4 & 6):
   for any `z ≥ 0` and integer `q ≥ 1`, `z^q - 1 ≥ q * (z - 1)`.
3. `nonshort_quantitative_shortening` (Theorem `nonshort`, part 2, Section 23):
   optimization of `ε ∈ (0, 1/2]` in `c * t^(n+1) * ε^(2n-1) * (D_X - C * ε * P_g)` under
   `P_g ≤ C₀ * D_X`, yielding a fixed fractional shortening on a set of measure `≥ c' t^(n+1) D_X`.
4. `char_two_one_add_pow_two_pow` (Theorem `graphlift`, Magnus expansion mod 2):
   in any ring of characteristic `2`, `(1 + X)^2 = 1 + X^2`, and by induction
   `(1 + X)^(2^k) = 1 + X^(2^k)`.
-/

@[expose] public section

open Finset

namespace MarkedLengthMaps

/-- Hilbert–Schmidt conformal defect decomposition (Theorem `weakconformal`, Section 7):
for any `n × n` real matrix `A` with `n ≥ 1`,
`∑ i, ∑ j, (A i j - (tr A / n) * I i j)^2 = (∑ i, ∑ j, (A i j)^2) - (tr A)^2 / n ≥ 0`,
and equality holds iff `A = (tr A / n) • 1`. -/
theorem conformal_defect_orthogonal_decomp {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) :
    let trA := Matrix.trace A
    let lam := trA / (n : ℝ)
    (∑ i : Fin n, ∑ j : Fin n, (A i j - lam * (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) - trA ^ 2 / (n : ℝ) ∧
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) - trA ^ 2 / (n : ℝ) ∧
    ((∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) - trA ^ 2 / (n : ℝ) = 0 ↔
      A = lam • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro trA lam
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Compute ∑ i, ∑ j, (A i j) * (1 i j) = tr A and ∑ i, ∑ j, (1 i j)^2 = n.
  have hcross : (∑ i : Fin n, ∑ j : Fin n, A i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j) = trA := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, A i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j) = A i i := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [Matrix.one_apply_eq]
      · intro j _ hji
        simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro h; exact (h (Finset.mem_univ i)).elim
    simp_rw [hrow]
    rfl
  have hones : (∑ i : Fin n, ∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2) = (n : ℝ) := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2) = (1 : ℝ) := by
      intro i
      rw [Finset.sum_eq_single i]
      · simp [Matrix.one_apply_eq]
      · intro j _ hji
        simp [Matrix.one_apply_ne (Ne.symm hji)]
      · intro h; exact (h (Finset.mem_univ i)).elim
    simp_rw [hrow]
    simp
  have hdecomp :
      (∑ i : Fin n, ∑ j : Fin n, (A i j - lam * (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2) =
        (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2) - trA ^ 2 / (n : ℝ) := by
    have hexp : ∀ i j : Fin n,
        (A i j - lam * (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 =
          (A i j) ^ 2 - 2 * lam * (A i j * (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
          lam ^ 2 * ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcross, hones]
    dsimp only [lam]
    field_simp [hn_pos.ne']
    ring
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      (A i j - lam * (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hdecomp, hdecomp ▸ hnn, ?_⟩
  rw [← hdecomp]
  constructor
  · intro h0
    ext i j
    have hi : ∑ j' : Fin n, (A i j' - lam * (1 : Matrix (Fin n) (Fin n) ℝ) i j') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h0 i (Finset.mem_univ i)
    have hij : (A i j - lam * (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    have hsub : A i j - lam * (1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 := sq_eq_zero_iff.mp hij
    simpa [Matrix.smul_apply, smul_eq_mul] using sub_eq_zero.mp hsub
  · intro hA
    rw [hA]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    simp [Matrix.smul_apply, smul_eq_mul]

/-- Convex power inequality from `canonicalmap` (Section 4):
for every `z ≥ 0` and integer `q ≥ 1`, `q * (z - 1) ≤ z ^ q - 1`. -/
theorem convex_speed_pow_lower {z : ℝ} (hz : 0 ≤ z) :
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) * (z - 1) ≤ z ^ q - 1 := by
  intro q hq
  induction q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hih := ih hm
      -- z^(m+2) - 1 = z * (z^(m+1) - 1) + (z - 1)
      -- Since z ≥ 0 and z^(m+1) - 1 ≥ (m+1)*(z - 1):
      -- z*(z^(m+1) - 1) + (z - 1) ≥ (m+1)*z*(z - 1) + (z - 1)
      --   = (m+2)*(z - 1) + (m+1)*(z - 1)^2 ≥ (m+2)*(z - 1).
      have h1 : z * ((m + 1 : ℕ) * (z - 1)) ≤ z * (z ^ (m + 1) - 1) :=
        mul_le_mul_of_nonneg_left hih hz
      have hsq : 0 ≤ ((m + 1 : ℕ) : ℝ) * (z - 1) ^ 2 := by positivity
      have hpow : z ^ (m + 2) = z * z ^ (m + 1) := by rw [pow_succ']
      push_cast at h1 ⊢
      nlinarith

/-- Quantitative shortening consequence of Theorem `nonshort` (part 2, Section 23):
if `μ_short(ε) ≥ c * t^(n+1) * ε^(2n-1) * (D_X - C * ε * P_g)` for all `0 < ε ≤ 1/2`
and `P_g ≤ C₀ * D_X`, then choosing `ε = min (1/2) (1 / (2 * C * C₀))` produces a uniform
constant `c' > 0` (independent of `t` and `D_X`) with `c' * t^(n+1) * D_X ≤ μ_short(ε)`. -/
theorem nonshort_quantitative_shortening {n : ℕ} {c C C₀ t D_X P_g : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hC₀ : 0 < C₀) (ht : 0 < t) (hD : 0 ≤ D_X)
    (hP : P_g ≤ C₀ * D_X)
    {μ_short : ℝ → ℝ}
    (hquant : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      c * t ^ (n + 1) * ε ^ (2 * n - 1) * (D_X - C * ε * P_g) ≤ μ_short ε) :
    ∃ ε c' : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < c' ∧ c' * t ^ (n + 1) * D_X ≤ μ_short ε := by
  let ε : ℝ := min (1 / 2) (1 / (2 * C * C₀))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_inv : ε ≤ 1 / (2 * C * C₀) := min_le_right _ _
  let c' : ℝ := (c / 2) * ε ^ (2 * n - 1)
  have hc'_pos : 0 < c' := mul_pos (by linarith) (pow_pos hε_pos _)
  refine ⟨ε, c', hε_pos, hε_le_half, hc'_pos, ?_⟩
  have h1 := hquant ε hε_pos hε_le_half
  have hCC : C * ε * C₀ ≤ 1 / 2 := by
    have hmul : ε * (2 * C * C₀) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2 * C * C₀)).mp hε_le_inv
    linarith
  have hP_bound : C * ε * P_g ≤ (1 / 2 : ℝ) * D_X := by
    have hmul1 : C * ε * P_g ≤ C * ε * (C₀ * D_X) :=
      mul_le_mul_of_nonneg_left hP (by positivity)
    have hmul2 : (C * ε * C₀) * D_X ≤ (1 / 2 : ℝ) * D_X :=
      mul_le_mul_of_nonneg_right hCC hD
    linarith
  have hdiff : (1 / 2 : ℝ) * D_X ≤ D_X - C * ε * P_g := by linarith
  have hcoef_nn : 0 ≤ c * t ^ (n + 1) * ε ^ (2 * n - 1) := by positivity
  have h2 : c * t ^ (n + 1) * ε ^ (2 * n - 1) * ((1 / 2 : ℝ) * D_X) ≤
      c * t ^ (n + 1) * ε ^ (2 * n - 1) * (D_X - C * ε * P_g) :=
    mul_le_mul_of_nonneg_left hdiff hcoef_nn
  have hrew : c' * t ^ (n + 1) * D_X =
      c * t ^ (n + 1) * ε ^ (2 * n - 1) * ((1 / 2 : ℝ) * D_X) := by
    dsimp only [c']; ring
  linarith

/-- Magnus expansion mod 2 identity (`graphlift`, "Enlarging a finite graph"):
in any ring `R` of characteristic `2` (such as truncated noncommuting polynomials over `ZMod 2`),
`(1 + X) ^ (2 ^ k) = 1 + X ^ (2 ^ k)` for every `k : ℕ`. -/
theorem char_two_one_add_pow_two_pow {R : Type*} [Ring R] [CharP R 2] (X : R) :
    ∀ k : ℕ, (1 + X) ^ (2 ^ k) = 1 + X ^ (2 ^ k) := by
  have hsq : ∀ Y : R, (1 + Y) ^ 2 = 1 + Y ^ 2 := fun Y => by
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    calc
      (1 + Y) ^ 2 = (1 + Y) * (1 + Y) := sq (1 + Y)
      _ = 1 + (1 + 1) * Y + Y * Y := by noncomm_ring
      _ = 1 + (2 : R) * Y + Y ^ 2 := by rw [one_add_one_eq_two, ← sq]
      _ = 1 + Y ^ 2 := by rw [h2, zero_mul, add_zero]
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, hsq, ← pow_mul]

end MarkedLengthMaps
