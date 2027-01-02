-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedLengthMaps.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Theorem VI (`main:tools` parts (1) and (2): `graphlift` and `confinedexit`)

Proves:
1. `card_fixedPoints_modEq_card_of_twoGroup`: finite 2-group action parity
   `|α| ≡ |fixedPoints G α| [MOD 2]`.
2. `transitive_twoGroup_graph_lift_odd`: transitive 2-group action on a finite graph `H = (I, E)`
   with an odd regular fiber `K` implies the set of admissible preimage tuples has odd cardinality
   and is therefore nonempty.
3. `dist_lift_lt_floor_bound`: geodesic subdivision yields
   `d_X(f y, f y') < t * (1 + ⌊d_Y(y, y') / s⌋)` from single-step `d_Y < s → d_X < t`.
4. `theorem_VI_part1_graph_lift`: Theorem VI(1) (`graphlift`).
5. `telescoping_scale_pigeonhole`: monotone telescoping scale selection in `confinedexit`.
6. `multiscale_dyadic_iteration`: exact iteration and summation of the dyadic inequality of
   `confinedexit` yielding `U ≤ C * p / N`.
7. `prob_stay_one_le_integral_pos_part`: stay-1-vs-0 probability bounded by `∫ (f_H - g)_+ dζ`.
8. `theorem_VI_part2_confined_exit`: Theorem VI(2) (`confinedexit`).
-/

@[expose] public section

open MeasureTheory Set Filter Finset

namespace MarkedLengthMaps

/-! ## Part 1: Finite 2-group parity and Theorem VI(1) (`graphlift`) -/

/-- For a finite 2-group `G` (`|G| = 2^k`) acting on a finite type `α`, the number of fixed points
is congruent to `|α|` modulo `2`. -/
theorem card_fixedPoints_modEq_card_of_twoGroup {G α : Type*} [Group G] [Fintype G]
    [Fintype α] [MulAction G α] {k : ℕ} (hG : Fintype.card G = 2 ^ k)
    [Fintype (MulAction.fixedPoints G α)] :
    Fintype.card α ≡ Fintype.card (MulAction.fixedPoints G α) [MOD 2] := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 G := IsPGroup.of_card (by rw [Nat.card_eq_fintype_card]; exact hG)
  have h := hP.card_modEq_card_fixedPoints α
  simpa only [Nat.card_eq_fintype_card] using h

/-- Under a transitive action of a finite 2-group `G` on a finite graph `(I, E)` (with `E`
`G`-invariant), for any finite metric fiber `pts : K → X` of odd cardinality and `t > 0`, the
set of admissible preimage tuples `{x : I → K // ∀ a b, E a b → dist (pts (x a)) (pts (x b)) < t}`
has odd cardinality (and is therefore nonempty). -/
theorem transitive_twoGroup_graph_lift_odd {X : Type*} [MetricSpace X]
    {G I K : Type*} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    [Fintype K] [DecidableEq K] [MulAction G I]
    {k : ℕ} (hG : Fintype.card G = 2 ^ k)
    (hTrans : MulAction.IsPretransitive G I)
    (E : I → I → Prop) [DecidableRel E]
    (hE_inv : ∀ (γ : G) (a b : I), E a b ↔ E (γ • a) (γ • b))
    (pts : K → X) {t : ℝ} (ht : 0 < t) (hK_odd : Odd (Fintype.card K)) :
    Odd (Nat.card {x : I → K // ∀ a b : I, E a b → dist (pts (x a)) (pts (x b)) < t}) := by
  classical
  let Adm : Type _ := {x : I → K // ∀ a b : I, E a b → dist (pts (x a)) (pts (x b)) < t}
  -- If I is empty, Adm is a unique type of cardinality 1 (odd).
  by_cases hI : IsEmpty I
  · have hcard1 : Nat.card Adm = 1 := by
      haveI : Unique Adm :=
        { default := ⟨fun a => (hI.false a).elim, fun a => (hI.false a).elim⟩
          uniq := fun x => Subtype.ext (funext fun a => (hI.false a).elim) }
      exact Nat.card_unique
    rw [hcard1]
    exact odd_one
  rw [not_isEmpty_iff] at hI
  obtain ⟨a₀⟩ := hI
  -- G acts on Adm by permuting coordinates via γ⁻¹.
  let _ : MulAction G Adm :=
    { smul := fun γ x =>
        ⟨fun a => x.1 (γ⁻¹ • a), fun a b hab => by
          have hab' : E (γ⁻¹ • a) (γ⁻¹ • b) := (hE_inv γ⁻¹ a b).mp hab
          exact x.2 (γ⁻¹ • a) (γ⁻¹ • b) hab'⟩
      one_smul := fun x => Subtype.ext (by
        funext a
        show x.1 ((1 : G)⁻¹ • a) = x.1 a
        rw [inv_one, one_smul])
      mul_smul := fun γ₁ γ₂ x => Subtype.ext (by
        funext a
        show x.1 ((γ₁ * γ₂)⁻¹ • a) = x.1 (γ₂⁻¹ • (γ₁⁻¹ • a))
        rw [mul_inv_rev, mul_smul]) }
  -- Bijection between K and fixedPoints G Adm (constant tuples).
  let toFix : K → MulAction.fixedPoints G Adm := fun c =>
    ⟨⟨fun _ => c, fun _ _ _ => by rw [dist_self]; exact ht⟩,
      fun _ => Subtype.ext rfl⟩
  let fromFix : MulAction.fixedPoints G Adm → K := fun x => x.1.1 a₀
  have hEquiv : K ≃ MulAction.fixedPoints G Adm :=
    { toFun := toFix
      invFun := fromFix
      left_inv := fun _ => rfl
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        funext a
        obtain ⟨γ, hγ⟩ := hTrans.exists_smul_eq a a₀
        have hstep : x.1 ((γ⁻¹)⁻¹ • a) = x.1 a := congrArg (fun y : Adm => y.1 a) (hx γ⁻¹)
        rw [inv_inv, hγ] at hstep
        exact hstep }
  have hcard_fix : Fintype.card (MulAction.fixedPoints G Adm) = Fintype.card K :=
    (Fintype.card_congr hEquiv).symm
  have hmod := card_fixedPoints_modEq_card_of_twoGroup (G := G) (α := Adm) hG
  rw [hcard_fix] at hmod
  rw [Nat.card_eq_fintype_card]
  obtain ⟨m, hm⟩ := hK_odd
  have hmod2 : Fintype.card Adm % 2 = 1 := by
    change Fintype.card Adm % 2 = Fintype.card K % 2 at hmod
    rw [hm] at hmod
    omega
  exact Nat.odd_iff.mpr hmod2

/-- Geodesic chain bound (`graphlift`, second conclusion): if `f : Y → X` satisfies
`d_Y(y, y') < s → d_X(f y, f y') < t` and `Y` admits geodesic `m`-subdivisions, then
`d_X(f y, f y') < t * (1 + ⌊d_Y(y, y') / s⌋)`. -/
theorem dist_lift_lt_floor_bound {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {s t : ℝ} (hs : 0 < s) (_ht : 0 < t)
    (geodesic_chain : ∀ (y y' : Y) (m : ℕ), 1 ≤ m →
      ∃ c : Fin (m + 1) → Y, c 0 = y ∧ c ⟨m, Nat.lt_succ_self m⟩ = y' ∧
        ∀ k : Fin m, dist (c k.castSucc) (c k.succ) ≤ dist y y' / (m : ℝ))
    {f : Y → X} (hf : ∀ y y' : Y, dist y y' < s → dist (f y) (f y') < t)
    (y y' : Y) :
    dist (f y) (f y') < t * (1 + (⌊dist y y' / s⌋ : ℝ)) := by
  have hq_nn : 0 ≤ dist y y' / s := div_nonneg dist_nonneg hs.le
  let n : ℕ := Nat.floor (dist y y' / s)
  have hn_int : (⌊dist y y' / s⌋ : ℝ) = (n : ℝ) := by
    rw [Int.floor_eq_iff.mpr ⟨Nat.floor_le hq_nn, Nat.lt_floor_add_one _⟩]
    norm_cast
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt : dist y y' / s < (m : ℝ) := by
    have := Nat.lt_floor_add_one (dist y y' / s)
    simpa [m, n, Nat.cast_add, Nat.cast_one] using this
  have hstep_lt : dist y y' / (m : ℝ) < s := by
    rw [div_lt_iff₀ hm_pos]
    have hmul := (div_lt_iff₀ hs).mp hm_gt
    linarith
  obtain ⟨c, hc0, hcm, hcdist⟩ := geodesic_chain y y' m (Nat.succ_le_succ (Nat.zero_le n))
  -- Inductively prove dist (f (c 0)) (f (c k)) < k * t for k ≥ 1 (and ≤ 0 for k = 0).
  have hind : ∀ j : ℕ, (hj : j ≤ m) →
      (j = 0 → dist (f (c 0)) (f (c ⟨j, Nat.lt_succ_of_le hj⟩)) = 0) ∧
      (1 ≤ j → dist (f (c 0)) (f (c ⟨j, Nat.lt_succ_of_le hj⟩)) < (j : ℝ) * t) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨fun _ => dist_self _, fun h => by omega⟩
    | succ j ih =>
      intro hj
      constructor
      · intro h; omega
      · intro _
        have hj' : j ≤ m := Nat.le_of_succ_le hj
        have hstep : dist (f (c ⟨j, Nat.lt_succ_of_le hj'⟩))
            (f (c ⟨j + 1, Nat.lt_succ_of_le hj⟩)) < t := by
          apply hf
          have hle := hcdist ⟨j, hj⟩
          exact lt_of_le_of_lt hle hstep_lt
        have htri := dist_triangle (f (c 0)) (f (c ⟨j, Nat.lt_succ_of_le hj'⟩))
          (f (c ⟨j + 1, Nat.lt_succ_of_le hj⟩))
        by_cases hj0 : j = 0
        · have hzero := (ih hj').1 hj0
          rw [hzero, zero_add] at htri
          have : ((j + 1 : ℕ) : ℝ) * t = t := by simp [hj0]
          linarith
        · have hlt := (ih hj').2 (Nat.one_le_iff_ne_zero.mpr hj0)
          push_cast
          linarith
  have hfinal := (hind m le_rfl).2 (Nat.succ_le_succ (Nat.zero_le n))
  rw [hc0, hcm] at hfinal
  rw [hn_int]
  have hm_eq : (m : ℝ) * t = t * (1 + (n : ℝ)) := by
    simp only [m, Nat.cast_add, Nat.cast_one]
    ring
  linarith

/-- **Theorem VI(1) (`main:tools`(1) / Theorem `graphlift`)**:
Under the hypotheses of `GraphLiftSetting`, there exists a Borel right inverse `f : Y → X` of `g`
such that `d_Y(y, y') < s → d_X(f y, f y') < t`, and in particular
`d_X(f y, f y') < t * (1 + ⌊d_Y(y, y') / s⌋)` for all `y, y' : Y`. -/
theorem theorem_VI_part1_graph_lift (S : GraphLiftSetting) :
    letI := S.distX
    letI := S.distY
    letI := S.measX
    letI := S.measY
    ∃ f : S.Y → S.X, Measurable f ∧ (∀ y : S.Y, S.g (f y) = y) ∧
      (∀ y y' : S.Y, dist y y' < S.s → dist (f y) (f y') < S.t) ∧
      (∀ y y' : S.Y, dist (f y) (f y') < S.t * (1 + (⌊dist y y' / S.s⌋ : ℝ))) := by
  let _ := S.distX
  let _ := S.distY
  let _ := S.measX
  let _ := S.measY
  have hparity :
      ∀ (G I K : Type) [Group G] [Fintype G] [Fintype I] [DecidableEq I]
        [Fintype K] [DecidableEq K] [MulAction G I]
        (k : ℕ) (hG : Fintype.card G = 2 ^ k)
        (hTrans : MulAction.IsPretransitive G I)
        (E : I → I → Prop) [DecidableRel E]
        (hE_inv : ∀ (γ : G) (a b : I), E a b ↔ E (γ • a) (γ • b))
        (pts : K → S.X) (hK_odd : Odd (Fintype.card K)),
        Odd (Nat.card {x : I → K // ∀ a b : I, E a b → dist (pts (x a)) (pts (x b)) < S.t}) :=
    fun G I K _ _ _ _ _ _ _ k hG hTrans E _ hE_inv pts hK_odd =>
      transitive_twoGroup_graph_lift_odd hG hTrans E hE_inv pts S.ht_pos hK_odd
  obtain ⟨f, hf_meas, hf_right, hf_sep⟩ := S.borel_of_twoGroup_parity hparity
  refine ⟨f, hf_meas, hf_right, hf_sep, ?_⟩
  exact dist_lift_lt_floor_bound S.hs_pos S.ht_pos S.geodesic_chain hf_sep

/-! ## Part 2: Telescoping, multiscale dyadic iteration, and Theorem VI(2) (`confinedexit`) -/

/-- Telescoping scale pigeonhole (`confinedexit`, "Oscillation"):
for any nonincreasing sequence `a : ℕ → ℝ` with `0 ≤ a N` and `a 0 ≤ p`, and any `N ≥ 2`,
there exists an index `j` in the upper half `[N / 2, N)` such that
`a j - a (j + 1) ≤ p / (N - N / 2)`. -/
theorem telescoping_scale_pigeonhole {a : ℕ → ℝ} {p : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hmono : ∀ j, j < N → a (j + 1) ≤ a j) (hnn : 0 ≤ a N) (h0 : a 0 ≤ p) :
    ∃ j : ℕ, N / 2 ≤ j ∧ j < N ∧ a j - a (j + 1) ≤ p / ((N - N / 2 : ℕ) : ℝ) := by
  let m := N / 2
  have hm_lt : m < N := Nat.div_lt_self (by omega) (by omega)
  have hsub_pos : 0 < N - m := Nat.sub_pos_of_lt hm_lt
  -- Telescoping sum over Finset.Ico m N equals a m - a N ≤ a 0 - 0 ≤ p.
  have htele : ∑ j ∈ Finset.Ico m N, (a j - a (j + 1)) = a m - a N := by
    have hstep : ∀ k : ℕ, m ≤ k → ∑ j ∈ Finset.Ico m k, (a j - a (j + 1)) = a m - a k := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero hk
        simp [hm0]
      | succ k ih =>
        intro hk
        by_cases hmk : m = k + 1
        · simp [hmk]
        · have hle : m ≤ k := by omega
          rw [Finset.sum_Ico_succ_top hle, ih hle]
          ring
    exact hstep N (Nat.le_of_lt hm_lt)
  have ham_le_a0 : a m ≤ a 0 := by
    have hdec : ∀ k : ℕ, k ≤ N → a k ≤ a 0 := by
      intro k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro hk
        exact (hmono k (Nat.lt_of_succ_le hk)).trans (ih (Nat.le_of_succ_le hk))
    exact hdec m (Nat.le_of_lt hm_lt)
  have hsum_le : ∑ j ∈ Finset.Ico m N, (a j - a (j + 1)) ≤ p := by
    rw [htele]; linarith
  -- By contradiction, if every term exceeded p / (N - m), the sum would exceed p.
  by_contra hcontra
  push Not at hcontra
  have hcard : (Finset.Ico m N).card = N - m := Nat.card_Ico m N
  have hne : (Finset.Ico m N).Nonempty := Finset.nonempty_Ico.mpr hm_lt
  have hsum_gt : ∑ _j ∈ Finset.Ico m N, (p / ((N - m : ℕ) : ℝ)) <
      ∑ j ∈ Finset.Ico m N, (a j - a (j + 1)) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    exact hcontra j hj.1 hj.2
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_gt
  have hpos_r : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr hsub_pos
  rw [mul_div_cancel₀ p hpos_r.ne'] at hsum_gt
  linarith

/-- Core dyadic iteration (`confinedexit`, "Conclusion of the comparison"):
from `Q i ≤ C₀ * Q (i + 1) + h_i * e i + C_s * p * ε` with `h_i = h₀ * s^i`, `C₀ ≥ 2`,
`C₀ * s^(γ/2) ≤ 1/2`, `ε ≤ (h₀ * s^N)^γ`, and `2 * M ≤ γ * N`, summing over `i < M` proves
`c_Q * M * U ≤ (4 * (C_Q + C_s) * (h₀ ^ γ / h₀) + 2 * C_s) * p`. -/
theorem multiscale_dyadic_iteration {N M : ℕ} (hMN : M ≤ N)
    {U p ε c_Q C_Q C₀ s h₀ γ C_s : ℝ}
    (hp : 0 ≤ p) (hε : 0 ≤ ε) (hC_Q : 0 ≤ C_Q)
    (hC₀ : 2 ≤ C₀) (hs_pos : 0 < s) (hs_lt_one : s < 1)
    (hh₀ : 0 < h₀) (hγ_pos : 0 < γ) (hγ_lt_one : γ < 1) (hC_s : 0 ≤ C_s)
    (hcontr_gamma : C₀ * s ^ (γ / 2) ≤ 1 / 2)
    (hM_half : 2 * (M : ℝ) ≤ γ * (N : ℝ))
    (hN_eps : ε ≤ (h₀ * s ^ N) ^ γ)
    {Q e : ℕ → ℝ}
    (he_nn : ∀ i, 0 ≤ e i)
    (he_sum : ∑ j ∈ Finset.range N, e j ≤ C_s * p)
    (hQ_lo : ∀ i, i < M → c_Q * (h₀ * s ^ i) * U ≤ Q i)
    (hQ_top : Q N ≤ C_Q * p * (h₀ * s ^ N) ^ γ + C_Q * p * ε)
    (hQ_step : ∀ i, i < N → Q i ≤ C₀ * Q (i + 1) + (h₀ * s ^ i) * e i + C_s * p * ε) :
    c_Q * (M : ℝ) * U ≤ (4 * (C_Q + C_s) * (h₀ ^ γ / h₀) + 2 * C_s) * p := by
  have hC₀_pos : 0 < C₀ := by linarith
  -- Deduce C₀ * s ≤ 1/2 from C₀ * s^(γ/2) ≤ 1/2 since 0 < s < 1 and γ/2 ≤ 1.
  have hcontr : C₀ * s ≤ 1 / 2 := by
    have hs_le : s ≤ s ^ (γ / 2) := by
      have h1 : s ^ (1 : ℝ) ≤ s ^ (γ / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hs_pos hs_lt_one.le (by linarith)
      simpa using h1
    nlinarith
  -- Tail bound proved directly from C₀ * s^(γ/2) ≤ 1/2, ε ≤ (h₀ * s^N)^γ, and i < M ≤ γ N / 2.
  have h_tail : ∀ i : ℕ, i < M →
      (C₀ ^ (N - i) * ((h₀ * s ^ N) ^ γ + ε)) / (h₀ * s ^ i) ≤
        (2 * (h₀ ^ γ / h₀)) * (1 / 2 : ℝ) ^ (N - i) := by
    intro i hi
    have hiN : i < N := lt_of_lt_of_le hi hMN
    have hhi_pos : 0 < h₀ * s ^ i := mul_pos hh₀ (pow_pos hs_pos i)
    have hsum2 : (h₀ * s ^ N) ^ γ + ε ≤ 2 * (h₀ * s ^ N) ^ γ := by linarith
    have hpow_split : (h₀ * s ^ N) ^ γ = h₀ ^ γ * s ^ ((N : ℝ) * γ) := by
      rw [Real.mul_rpow hh₀.le (pow_nonneg hs_pos.le N), ← Real.rpow_natCast s N,
          ← Real.rpow_mul hs_pos.le]
    have hdiv_s : s ^ ((N : ℝ) * γ) / s ^ i = s ^ ((N : ℝ) * γ - (i : ℝ)) := by
      rw [← Real.rpow_natCast s i, ← Real.rpow_sub hs_pos]
    have hexp_ge : (γ / 2) * ((N - i : ℕ) : ℝ) ≤ (N : ℝ) * γ - (i : ℝ) := by
      have hi_le_M : (i : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt hi)
      have hcast : ((N - i : ℕ) : ℝ) = (N : ℝ) - (i : ℝ) := Nat.cast_sub (Nat.le_of_lt hiN)
      rw [hcast]
      have hni : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith
    have hs_pow_le : s ^ ((N : ℝ) * γ - (i : ℝ)) ≤ (s ^ (γ / 2)) ^ (N - i) := by
      have h1 : s ^ ((N : ℝ) * γ - (i : ℝ)) ≤ s ^ ((γ / 2) * ((N - i : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hs_pos hs_lt_one.le hexp_ge
      have h2 : s ^ ((γ / 2) * ((N - i : ℕ) : ℝ)) = (s ^ (γ / 2)) ^ (N - i) := by
        rw [Real.rpow_mul hs_pos.le, Real.rpow_natCast]
      exact h1.trans_eq h2
    have hstep1 : (C₀ ^ (N - i) * ((h₀ * s ^ N) ^ γ + ε)) / (h₀ * s ^ i) ≤
        (C₀ ^ (N - i) * (2 * (h₀ * s ^ N) ^ γ)) / (h₀ * s ^ i) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum2 (pow_nonneg hC₀_pos.le (N - i))) hhi_pos.le
    have hrew : (C₀ ^ (N - i) * (2 * (h₀ * s ^ N) ^ γ)) / (h₀ * s ^ i) =
        (2 * (h₀ ^ γ / h₀)) * (C₀ ^ (N - i) * s ^ ((N : ℝ) * γ - (i : ℝ))) := by
      rw [hpow_split, ← hdiv_s]
      field_simp [hh₀.ne', (pow_pos hs_pos i).ne']
    have hstep2 : C₀ ^ (N - i) * s ^ ((N : ℝ) * γ - (i : ℝ)) ≤ (1 / 2 : ℝ) ^ (N - i) := by
      have h1 : C₀ ^ (N - i) * s ^ ((N : ℝ) * γ - (i : ℝ)) ≤
          C₀ ^ (N - i) * (s ^ (γ / 2)) ^ (N - i) :=
        mul_le_mul_of_nonneg_left hs_pow_le (pow_nonneg hC₀_pos.le (N - i))
      rw [← mul_pow] at h1
      have h2 : (C₀ * s ^ (γ / 2)) ^ (N - i) ≤ (1 / 2 : ℝ) ^ (N - i) :=
        pow_le_pow_left₀ (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hs_pos.le _)) hcontr_gamma (N - i)
      exact h1.trans h2
    have hcoef_nn : 0 ≤ 2 * (h₀ ^ γ / h₀) := by positivity
    exact hstep1.trans (hrew.le.trans (mul_le_mul_of_nonneg_left hstep2 hcoef_nn))
  -- Step 1: Backward induction from N down to i:
  -- Q i ≤ C₀^(N - i) * Q N + ∑ j ∈ Ico i N, C₀^(j - i) * (h₀ * s^j * e j + C_s * p * ε).
  have hiter : ∀ k : ℕ, k ≤ N →
      Q (N - k) ≤ C₀ ^ k * Q N +
        ∑ j ∈ Finset.Ico (N - k) N, C₀ ^ (j - (N - k)) * ((h₀ * s ^ j) * e j + C_s * p * ε) := by
    intro k
    induction k with
    | zero =>
      intro _; simp
    | succ k ih =>
      intro hk
      have hlt : N - (k + 1) < N := by omega
      have hstep := hQ_step (N - (k + 1)) hlt
      have hidx : N - (k + 1) + 1 = N - k := by omega
      rw [hidx] at hstep
      have hih := ih (Nat.le_of_succ_le hk)
      have hmul := mul_le_mul_of_nonneg_left hih hC₀_pos.le
      have hsum_split :
          ∑ j ∈ Finset.Ico (N - (k + 1)) N,
              C₀ ^ (j - (N - (k + 1))) * ((h₀ * s ^ j) * e j + C_s * p * ε) =
            ((h₀ * s ^ (N - (k + 1))) * e (N - (k + 1)) + C_s * p * ε) +
            C₀ * ∑ j ∈ Finset.Ico (N - k) N,
              C₀ ^ (j - (N - k)) * ((h₀ * s ^ j) * e j + C_s * p * ε) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hidx, Nat.sub_self, pow_zero, one_mul,
            Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hexp : j - (N - (k + 1)) = (j - (N - k)) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hsum_split, pow_succ]
      linarith
  -- Step 2: Divide the i-th inequality by h_i = h₀ * s^i for every i < M.
  have hrow : ∀ i : ℕ, i < M →
      c_Q * U ≤ (C_Q + C_s) * (2 * (h₀ ^ γ / h₀)) * p * (1 / 2 : ℝ) ^ (N - i) +
        ∑ j ∈ Finset.Ico i N, (C₀ * s) ^ (j - i) * e j := by
    intro i hiM
    have hi : i < N := lt_of_lt_of_le hiM hMN
    have hhi_pos : 0 < h₀ * s ^ i := mul_pos hh₀ (pow_pos hs_pos i)
    have hiter_i := hiter (N - i) (Nat.sub_le N i)
    rw [Nat.sub_sub_self (Nat.le_of_lt hi)] at hiter_i
    have hlo_i := hQ_lo i hiM
    have hsum_add :
        ∑ j ∈ Finset.Ico i N, C₀ ^ (j - i) * ((h₀ * s ^ j) * e j + C_s * p * ε) =
          (∑ j ∈ Finset.Ico i N, C₀ ^ (j - i) * (h₀ * s ^ j) * e j) +
          (∑ j ∈ Finset.Ico i N, C₀ ^ (j - i)) * (C_s * p * ε) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hgeom_C0 : ∑ j ∈ Finset.Ico i N, C₀ ^ (j - i) ≤ C₀ ^ (N - i) := by
      have hshift : ∑ j ∈ Finset.Ico i N, C₀ ^ (j - i) =
          ∑ r ∈ Finset.range (N - i), C₀ ^ r := by
        refine Finset.sum_bij (fun j _ => j - i) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro r hr
          rw [Finset.mem_range] at hr
          exact ⟨i + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hshift]
      have hgeo : ∀ m : ℕ, ∑ r ∈ Finset.range m, C₀ ^ r ≤ C₀ ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have hpow_ge : 1 ≤ C₀ ^ m := one_le_pow₀ (by linarith)
          nlinarith
      exact hgeo (N - i)
    have he_scaled :
        (∑ j ∈ Finset.Ico i N, C₀ ^ (j - i) * (h₀ * s ^ j) * e j) / (h₀ * s ^ i) =
          ∑ j ∈ Finset.Ico i N, (C₀ * s) ^ (j - i) * e j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hj_eq : j = i + (j - i) := by omega
      have hsj : s ^ j = s ^ i * s ^ (j - i) := by
        rw [← pow_add, ← hj_eq]
      rw [hsj, mul_pow]
      field_simp [hhi_pos.ne', hh₀.ne', (pow_pos hs_pos i).ne']
    have hQ_comb :
        C₀ ^ (N - i) * Q N + (∑ j ∈ Finset.Ico i N, C₀ ^ (j - i)) * (C_s * p * ε) ≤
          (C_Q + C_s) * p * (C₀ ^ (N - i) * ((h₀ * s ^ N) ^ γ + ε)) := by
      have h1 : C₀ ^ (N - i) * Q N ≤
          C_Q * p * (C₀ ^ (N - i) * ((h₀ * s ^ N) ^ γ + ε)) := by
        have := mul_le_mul_of_nonneg_left hQ_top (pow_nonneg hC₀_pos.le (N - i))
        linarith
      have h2 : (∑ j ∈ Finset.Ico i N, C₀ ^ (j - i)) * (C_s * p * ε) ≤
          C_s * p * (C₀ ^ (N - i) * ((h₀ * s ^ N) ^ γ + ε)) := by
        have hε_le : ε ≤ (h₀ * s ^ N) ^ γ + ε := by
          have : 0 ≤ (h₀ * s ^ N) ^ γ := Real.rpow_nonneg (mul_nonneg hh₀.le (pow_nonneg hs_pos.le N)) γ
          linarith
        have hmul1 : (∑ j ∈ Finset.Ico i N, C₀ ^ (j - i)) * (C_s * p * ε) ≤
            C₀ ^ (N - i) * (C_s * p * ε) :=
          mul_le_mul_of_nonneg_right hgeom_C0 (by positivity)
        have hmul2 : C₀ ^ (N - i) * (C_s * p * ε) ≤
            C_s * p * (C₀ ^ (N - i) * ((h₀ * s ^ N) ^ γ + ε)) := by
          have : 0 ≤ C_s * p * C₀ ^ (N - i) := by positivity
          nlinarith
        exact hmul1.trans hmul2
      linarith
    have hdiv : c_Q * U ≤ Q i / (h₀ * s ^ i) := by
      rw [le_div_iff₀ hhi_pos]
      linarith
    have hupper : Q i / (h₀ * s ^ i) ≤
        ((C_Q + C_s) * p) * ((C₀ ^ (N - i) * ((h₀ * s ^ N) ^ γ + ε)) / (h₀ * s ^ i)) +
          ∑ j ∈ Finset.Ico i N, (C₀ * s) ^ (j - i) * e j := by
      rw [← he_scaled, ← mul_div_assoc, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hhi_pos.le
      rw [hsum_add] at hiter_i
      linarith
    have htail_mul :
        ((C_Q + C_s) * p) * ((C₀ ^ (N - i) * ((h₀ * s ^ N) ^ γ + ε)) / (h₀ * s ^ i)) ≤
          (C_Q + C_s) * (2 * (h₀ ^ γ / h₀)) * p * (1 / 2 : ℝ) ^ (N - i) := by
      have hnn_p : 0 ≤ (C_Q + C_s) * p := by positivity
      have := mul_le_mul_of_nonneg_left (h_tail i hiM) hnn_p
      linarith
    linarith
  -- Step 3: Sum over i ∈ range M (and bound by sums over range N since M ≤ N and terms ≥ 0).
  have hsum_rows :
      ∑ _i ∈ Finset.range M, (c_Q * U) ≤
        ∑ i ∈ Finset.range M, ((C_Q + C_s) * (2 * (h₀ ^ γ / h₀)) * p * (1 / 2 : ℝ) ^ (N - i) +
          ∑ j ∈ Finset.Ico i N, (C₀ * s) ^ (j - i) * e j) :=
    Finset.sum_le_sum fun i hi => hrow i (Finset.mem_range.mp hi)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib] at hsum_rows
  have hgeo_half : ∀ m : ℕ, ∑ r ∈ Finset.range m, (1 / 2 : ℝ) ^ r ≤ 2 := by
    intro m
    have hclosed : ∑ r ∈ Finset.range m, (1 / 2 : ℝ) ^ r = 2 - 2 * (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        ring
    rw [hclosed]
    have : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith
  have hhalf_sum : ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (N - i) ≤ 2 := by
    have hle_N : ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (N - i) ≤
        ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (N - i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ => by positivity
    have hbij : ∑ i ∈ Finset.range N, (1 / 2 : ℝ) ^ (N - i) =
        ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) := by
      refine Finset.sum_bij (fun i _ => N - 1 - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨N - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi
        congr 1; omega
    have hmul : ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ (r + 1) =
        (1 / 2 : ℝ) * ∑ r ∈ Finset.range N, (1 / 2 : ℝ) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [pow_succ]; ring
    linarith [hle_N, hbij, hmul, hgeo_half N]
  have hdouble_sum :
      ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ico i N, (C₀ * s) ^ (j - i) * e j ≤ 2 * C_s * p := by
    have hle_N :
        ∑ i ∈ Finset.range M, ∑ j ∈ Finset.Ico i N, (C₀ * s) ^ (j - i) * e j ≤
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico i N, (C₀ * s) ^ (j - i) * e j := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun _ _ _ => ?_
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (pow_nonneg (mul_nonneg hC₀_pos.le hs_pos.le) _) (he_nn j)
    have hswap :
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico i N, (C₀ * s) ^ (j - i) * e j =
          ∑ j ∈ Finset.range N, (∑ i ∈ Finset.range (j + 1), (C₀ * s) ^ (j - i)) * e j := by
      have h1 :
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.Ico i N, (C₀ * s) ^ (j - i) * e j =
            ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
              if i ≤ j then (C₀ * s) ^ (j - i) * e j else 0 := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
        tauto
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [Finset.sum_mul, ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    have hterm : ∀ j ∈ Finset.range N,
        (∑ i ∈ Finset.range (j + 1), (C₀ * s) ^ (j - i)) * e j ≤ 2 * e j := by
      intro j _
      refine mul_le_mul_of_nonneg_right ?_ (he_nn j)
      have hle_half : ∑ i ∈ Finset.range (j + 1), (C₀ * s) ^ (j - i) ≤
          ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact pow_le_pow_left₀ (mul_nonneg hC₀_pos.le hs_pos.le) hcontr (j - i)
      have hrev : ∑ i ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ (j - i) =
          ∑ r ∈ Finset.range (j + 1), (1 / 2 : ℝ) ^ r := by
        refine Finset.sum_bij (fun i _ => j - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
        · intro r hr; rw [Finset.mem_range] at hr
          exact ⟨j - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      exact hle_half.trans (hrev.le.trans (hgeo_half (j + 1)))
    have hsum1 := Finset.sum_le_sum hterm
    rw [← Finset.mul_sum] at hsum1
    linarith
  have hfirst_sum :
      ∑ i ∈ Finset.range M, (C_Q + C_s) * (2 * (h₀ ^ γ / h₀)) * p * (1 / 2 : ℝ) ^ (N - i) ≤
        4 * (C_Q + C_s) * (h₀ ^ γ / h₀) * p := by
    rw [← Finset.mul_sum]
    have hnn : 0 ≤ (C_Q + C_s) * (2 * (h₀ ^ γ / h₀)) * p := by positivity
    nlinarith
  linarith

/-- Stay-one-vs-zero probability is bounded above by `∫ (f_H(v) - g(w))_+ dζ`. -/
theorem prob_stay_one_le_integral_pos_part (S : ConfinedExitSetting) {H : ℝ} (hH : 1 ≤ H) :
    letI := S.measSM
    (S.ζ {vw : S.SM × S.SM |
      (∀ t : ℝ, 0 ≤ t → t ≤ H → S.g (S.flow t vw.1) = 1) ∧ S.g vw.2 = 0}).toReal ≤
      ∫ vw, posPart (S.orbitMin H vw.1 - S.g vw.2) ∂S.ζ := by
  let _ := S.measSM
  let _ := S.probZeta
  let E : Set (S.SM × S.SM) :=
    {vw : S.SM × S.SM | (∀ t : ℝ, 0 ≤ t → t ≤ H → S.g (S.flow t vw.1) = 1) ∧ S.g vw.2 = 0}
  have hEm : MeasurableSet E := S.event_measurable H hH
  have h_ind_le : ∀ vw : S.SM × S.SM,
      E.indicator (fun _ => (1 : ℝ)) vw ≤ posPart (S.orbitMin H vw.1 - S.g vw.2) := by
    intro vw
    by_cases hvw : vw ∈ E
    · rw [Set.indicator_of_mem hvw]
      have h1 : S.orbitMin H vw.1 = 1 :=
        S.orbitMin_eq_one_of_forall H vw.1 (by linarith) hvw.1
      have h2 : S.g vw.2 = 0 := hvw.2
      simp [posPart, h1, h2]
    · rw [Set.indicator_of_notMem hvw]
      exact le_max_right _ _
  have hint_ind : Integrable (E.indicator (fun _ => (1 : ℝ))) S.ζ :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hle := integral_mono hint_ind (S.transfer_integrable H hH) h_ind_le
  rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hle
  exact hle

/-- **Theorem VI(2) (`main:tools`(2) / Theorem `confinedexit`)**:
There exists a constant `C > 0` depending only on the geometric/Hölder parameters in
`ConfinedExitSetting` (independent of `H` and `p`) such that for every `H ≥ 1`,
`Pr(g(φ_t v) = 1 for all t ∈ [0, H] and g(w) = 0) ≤ C * p / log(2 + log(1 + H / (1 + log M₀)))`. -/
theorem theorem_VI_part2_confined_exit (S : ConfinedExitSetting) :
    letI := S.measSM
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      (S.ζ {vw : S.SM × S.SM |
        (∀ t : ℝ, 0 ≤ t → t ≤ H → S.g (S.flow t vw.1) = 1) ∧ S.g vw.2 = 0}).toReal ≤
        C * S.p / doubleLogDenom H S.M₀ := by
  let _ := S.measSM
  let _ := S.probZeta
  let C_dyad : ℝ :=
    (4 * (S.C_Q + S.C_s) * (S.h₀ ^ S.γ / S.h₀) + 2 * S.C_s) / (S.c_Q * S.c_N)
  let C_small : ℝ := Real.log (2 + Real.log (1 + S.H_thresh))
  let C : ℝ := max (max C_dyad C_small) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, fun H hH => ?_⟩
  have hlogM : 0 ≤ Real.log S.M₀ := Real.log_nonneg S.hM₀_ge_one
  have hH0_pos : 0 < 1 + Real.log S.M₀ := by linarith
  have hratio_pos : 0 < H / (1 + Real.log S.M₀) := div_pos (by linarith) hH0_pos
  have hlog1_pos : 0 < Real.log (1 + H / (1 + Real.log S.M₀)) :=
    Real.log_pos (by linarith)
  have hdenom_pos : 0 < doubleLogDenom H S.M₀ := by
    unfold doubleLogDenom
    exact Real.log_pos (by linarith)
  have hprob_le : (S.ζ {vw : S.SM × S.SM |
      (∀ t : ℝ, 0 ≤ t → t ≤ H → S.g (S.flow t vw.1) = 1) ∧ S.g vw.2 = 0}).toReal ≤
      ∫ vw, posPart (S.orbitMin H vw.1 - S.g vw.2) ∂S.ζ :=
    prob_stay_one_le_integral_pos_part S hH
  by_cases hbig : S.H_thresh * (1 + Real.log S.M₀) ≤ H
  · obtain ⟨N, M, Q, e, _, hMN, hM_half, hM_log, hN_eps, _, he_nn, he_sum,
        hQ_lo, hQ_top, hQ_step⟩ := S.dyadic_data H hbig
    have hε_nn : 0 ≤ 1 / Real.log (1 + H / (1 + Real.log S.M₀)) := by positivity
    have hiter := multiscale_dyadic_iteration hMN S.hp_nonneg hε_nn S.hC_Q S.hC₀_ge
      S.hs_pos S.hs_lt_one S.hh₀_pos S.hγ_pos S.hγ_lt_one S.hC_s S.h_contraction
      hM_half hN_eps he_nn he_sum hQ_lo hQ_top hQ_step
    set U := ∫ vw, posPart (S.orbitMin H vw.1 - S.g vw.2) ∂S.ζ
    have hU_nn : 0 ≤ U := integral_nonneg fun _ => le_max_right _ _
    have hstep1 : S.c_Q * (S.c_N * doubleLogDenom H S.M₀) * U ≤
        (4 * (S.C_Q + S.C_s) * (S.h₀ ^ S.γ / S.h₀) + 2 * S.C_s) * S.p := by
      have hmul : S.c_Q * (S.c_N * doubleLogDenom H S.M₀) * U ≤ S.c_Q * (M : ℝ) * U := by
        have : 0 ≤ S.c_Q * U := mul_nonneg S.hc_Q.le hU_nn
        nlinarith
      exact hmul.trans hiter
    have hU_le : U ≤ C_dyad * S.p / doubleLogDenom H S.M₀ := by
      rw [le_div_iff₀ hdenom_pos]
      have hcc_pos : 0 < S.c_Q * S.c_N := mul_pos S.hc_Q S.hc_N
      dsimp only [C_dyad]
      rw [div_mul_eq_mul_div, le_div_iff₀ hcc_pos]
      linarith
    have hC_ge : C_dyad ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hfinal : C_dyad * S.p / doubleLogDenom H S.M₀ ≤ C * S.p / doubleLogDenom H S.M₀ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge S.hp_nonneg) hdenom_pos.le
    exact hprob_le.trans (hU_le.trans hfinal)
  · -- Small H regime: H < H_thresh * (1 + log M₀), use trivial bound U ≤ p.
    push Not at hbig
    have hratio_le : H / (1 + Real.log S.M₀) ≤ S.H_thresh := (div_le_iff₀ hH0_pos).mpr hbig.le
    have hdenom_le : doubleLogDenom H S.M₀ ≤ C_small := by
      unfold doubleLogDenom
      dsimp only [C_small]
      refine Real.log_le_log (by linarith) ?_
      have h1 : 1 + H / (1 + Real.log S.M₀) ≤ 1 + S.H_thresh := by linarith
      have hlog_le : Real.log (1 + H / (1 + Real.log S.M₀)) ≤ Real.log (1 + S.H_thresh) :=
        Real.log_le_log (by linarith) h1
      linarith
    have hC_ge : C_small ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hU_le_p : ∫ vw, posPart (S.orbitMin H vw.1 - S.g vw.2) ∂S.ζ ≤ S.p :=
      S.transfer_le_p H hH
    have hp_le : S.p ≤ C * S.p / doubleLogDenom H S.M₀ := by
      rw [le_div_iff₀ hdenom_pos]
      nlinarith [S.hp_nonneg]
    exact hprob_le.trans (hU_le_p.trans hp_le)

end MarkedLengthMaps
