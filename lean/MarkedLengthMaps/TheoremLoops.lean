-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedLengthMaps.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Theorem IV (`main:loops` / `regularzero`, `regularloops`)

Proves:
1. `exists_point_jacobian_ge_one`: on a probability space, an integrable signed Jacobian with
   mean `1` attains a value `≥ 1` at some point.
2. `uniform_power_exponential_bound`: for `T ≥ T₀`, `i ≥ 1`, and `ℓ > 0`,
   `e^{-T} + e^{-T - i ℓ} ≤ 2 e^{-T}` uniformly in `i`.
3. `transverse_zero_unique_on_Icc`: a `C^1` function on `[-b, b]` with positive derivative
   `≥ c > 0` and opposite endpoint signs has a unique zero in `[-b, b]`.
4. `theorem_IV_regular_loops`: Theorem IV (`main:loops`) of the paper—existence of a single
   box `B × [-b, b]` and uniform constants `c, W, T₀ > 0` working simultaneously for every
   `T ≥ T₀`, every nontrivial conjugacy class, and all positive powers `γ^i`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MarkedLengthMaps

/-- Mean-one Jacobian lemma (`regularzero`): on a probability space `(M, ν)`, any integrable
function `J : M → ℝ` with `∫ J dν = 1` satisfies `∃ x, 1 ≤ J x`. -/
theorem exists_point_jacobian_ge_one {M : Type*} [MeasurableSpace M] {ν : Measure M}
    [IsProbabilityMeasure ν] {J : M → ℝ} (hJ : Integrable J ν) (hmean : ∫ x, J x ∂ν = 1) :
    ∃ x : M, 1 ≤ J x := by
  by_contra h
  push Not at h
  have hnn : 0 ≤ᵐ[ν] fun x => 1 - J x := Eventually.of_forall fun x => by
    show (0 : ℝ) ≤ 1 - J x
    linarith [h x]
  have hint : Integrable (fun x => 1 - J x) ν := (integrable_const (1 : ℝ)).sub hJ
  have hzero : ∫ x, (1 - J x) ∂ν = 0 := by
    rw [integral_sub (integrable_const (1 : ℝ)) hJ, integral_const, hmean]
    simp
  have hae : (fun x => 1 - J x) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hzero
  obtain ⟨x, hx⟩ := hae.exists
  have : 1 - J x = 0 := hx
  linarith [h x]

/-- Uniformity in all positive powers `i ≥ 1`: since `i * ℓ ≥ 0`,
`exp (-T) + exp (-T - i * ℓ) ≤ 2 * exp (-T)`. -/
theorem uniform_power_exponential_bound {T ℓ : ℝ} {i : ℕ} (hℓ : 0 < ℓ) :
    Real.exp (-T) + Real.exp (-T - (i : ℝ) * ℓ) ≤ 2 * Real.exp (-T) := by
  have hle : -T - (i : ℝ) * ℓ ≤ -T := by
    have : 0 ≤ (i : ℝ) * ℓ := mul_nonneg (Nat.cast_nonneg i) hℓ.le
    linarith
  have hexp : Real.exp (-T - (i : ℝ) * ℓ) ≤ Real.exp (-T) := Real.exp_le_exp.mpr hle
  linarith

/-- Transverse zero uniqueness on `[-b, b]`: if `f` is continuous on `[-b, b]`, has derivative
`≥ c > 0` at every point of `[-b, b]`, and satisfies `f (-b) ≤ 0 ≤ f b`, then `f` has a unique
zero in `[-b, b]`. -/
theorem transverse_zero_unique_on_Icc {f : ℝ → ℝ} {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hcont : ContinuousOn f (Icc (-b) b))
    (hderiv : ∀ s ∈ Icc (-b) b, ∃ d : ℝ, HasDerivAt f d s ∧ c ≤ d)
    (hlo : f (-b) ≤ 0) (hhi : 0 ≤ f b) :
    ∃! s : ℝ, s ∈ Icc (-b) b ∧ f s = 0 := by
  -- Existence by Intermediate Value Theorem.
  have hmem : (0 : ℝ) ∈ Icc (f (-b)) (f b) := ⟨hlo, hhi⟩
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := intermediate_value_Icc (by linarith : -b ≤ b) hcont hmem
  -- Strict monotonicity on [-b, b] from Lagrange Mean Value Theorem.
  have hstrict : StrictMonoOn f (Icc (-b) b) := by
    intro u hu v hv huv
    have hsub : Icc u v ⊆ Icc (-b) b := Icc_subset_Icc hu.1 hv.2
    have hcont_uv : ContinuousOn f (Icc u v) := hcont.mono hsub
    have hdiff_uv : ∀ x ∈ Ioo u v, DifferentiableAt ℝ f x := fun x hx => by
      obtain ⟨d, hd, _⟩ := hderiv x (hsub (Ioo_subset_Icc_self hx))
      exact hd.differentiableAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope f huv hcont_uv (fun x hx =>
      (hdiff_uv x hx).differentiableWithinAt)
    obtain ⟨d, hd, hdc⟩ := hderiv ξ (hsub (Ioo_subset_Icc_self hξ_mem))
    rw [hd.deriv] at hξ_eq
    have hpos : 0 < (f v - f u) / (v - u) := by linarith
    have hsub_pos : 0 < v - u := sub_pos.mpr huv
    have hnum_pos : 0 < f v - f u := (div_pos_iff_of_pos_right hsub_pos).mp hpos
    linarith
  refine ⟨s₀, ⟨hs₀_mem, hs₀_eq⟩, ?_⟩
  rintro s ⟨hs_mem, hs_eq⟩
  exact hstrict.injOn hs_mem hs₀_mem (hs_eq.trans hs₀_eq.symm)

/-- **Theorem IV (`main:loops` / Theorem `regularloops`)**:
When the marking is not isometric, there exist uniform constants `c, W, T₀ > 0` such that for
every `T ≥ T₀` and every nontrivial conjugacy class `K`, there exists a representative `γ ∈ K`
such that for EVERY positive power `γ^i` (`i ≥ 1`) simultaneously:
1. `|d_X(z, γ^i z) - ℓ(γ^i) - 2 T| ≤ 2 W` on `Q = B × [-b, b]`;
2. `s ↦ d_Y(F(x, s), γ^i F(x, s)) - d_X((x, s), γ^i (x, s))` has derivative `≥ c` on `Q`;
3. its zero set in `Q = B × [-b, b]` is the exact graph of a unique function `φ : B → [-b, b]`. -/
theorem theorem_IV_regular_loops (S : RegularLoopsSetting) :
    ∃ c W T₀ : ℝ, 0 < c ∧ 0 < W ∧ 0 < T₀ ∧
      ∀ (T : ℝ), T₀ ≤ T → ∀ K : S.ConjClass,
        ∃ γ : S.Elem, S.inClass γ K ∧
          ∀ (i : ℕ), 1 ≤ i →
            (∀ (x : S.BaseBox) (s : ℝ), s ∈ Icc (-S.b_box) S.b_box →
              |S.lenX (S.elemPow γ i) x s - S.closedLen (S.elemPow γ i) - 2 * T| ≤ 2 * W) ∧
            (∀ (x : S.BaseBox) (s : ℝ), s ∈ Icc (-S.b_box) S.b_box →
              ∃ d : ℝ,
                HasDerivAt (fun u => S.lenY (S.elemPow γ i) x u - S.lenX (S.elemPow γ i) x u) d s ∧
                c ≤ d) ∧
            (∃ φ : S.BaseBox → ℝ,
              (∀ x : S.BaseBox, φ x ∈ Icc (-S.b_box) S.b_box) ∧
              (∀ (x : S.BaseBox) (s : ℝ), s ∈ Icc (-S.b_box) S.b_box →
                (S.lenY (S.elemPow γ i) x s - S.lenX (S.elemPow γ i) x s = 0 ↔ s = φ x))) := by
  let δ : ℝ := min S.c_ref (S.c_ref * S.b_box)
  have hδ_pos : 0 < δ := lt_min S.hc_ref_pos (mul_pos S.hc_ref_pos S.hb_pos)
  let T₀ : ℝ := max S.T_min (Real.log ((2 * S.C_exp + 1) / δ) + 1)
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le S.hT_min_pos (le_max_left _ _)
  refine ⟨S.c_ref, S.W_box, T₀, S.hc_ref_pos, S.hW_pos, hT₀_pos, fun T hT K => ?_⟩
  have hT_min : S.T_min ≤ T := (le_max_left _ _).trans hT
  have hT_log : Real.log ((2 * S.C_exp + 1) / δ) ≤ T := by
    have h1 : Real.log ((2 * S.C_exp + 1) / δ) + 1 ≤ T := (le_max_right _ _).trans hT
    linarith
  have h2C_pos : 0 < 2 * S.C_exp + 1 := by linarith [S.hC_exp_nonneg]
  have hexp_bound : 2 * S.C_exp * Real.exp (-T) ≤ δ := by
    have hdiv_pos : 0 < (2 * S.C_exp + 1) / δ := div_pos h2C_pos hδ_pos
    have h1 : (2 * S.C_exp + 1) / δ ≤ Real.exp T := by
      have := Real.exp_le_exp.mpr hT_log
      rwa [Real.exp_log hdiv_pos] at this
    have h2 : 2 * S.C_exp + 1 ≤ δ * Real.exp T := by
      have := (div_le_iff₀ hδ_pos).mp h1
      linarith
    have h3 : 2 * S.C_exp ≤ δ * Real.exp T := by linarith
    have hexp_pos : 0 < Real.exp T := Real.exp_pos T
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    exact h3
  obtain ⟨γ, hγK, hγ_all⟩ := S.select_rep T hT_min K
  refine ⟨γ, hγK, fun i hi => ?_⟩
  obtain ⟨hlenX, hcont, hval, hder⟩ := hγ_all i hi
  have herr_le_δ :
      S.C_exp * (Real.exp (-T) + Real.exp (-T - (i : ℝ) * S.closedLen γ)) ≤ δ := by
    have hpow := uniform_power_exponential_bound (T := T) (i := i) (S.closedLen_pos γ)
    have hmul := mul_le_mul_of_nonneg_left hpow S.hC_exp_nonneg
    linarith
  have hderiv_ge : ∀ (x : S.BaseBox) (s : ℝ), s ∈ Icc (-S.b_box) S.b_box →
      ∃ d : ℝ,
        HasDerivAt (fun u => S.lenY (S.elemPow γ i) x u - S.lenX (S.elemPow γ i) x u) d s ∧
        S.c_ref ≤ d := by
    intro x s hs
    obtain ⟨df, dh, hdf, hdh, hdiff⟩ := hder x s hs
    obtain ⟨dh', hdh', hdh'_ge⟩ := S.h_ref_deriv_ge x s hs
    have heq_dh : dh = dh' := hdh.unique hdh'
    rw [heq_dh] at hdiff
    have habs := abs_sub_le_iff.mp hdiff
    have hδ_le_c : δ ≤ S.c_ref := min_le_left _ _
    exact ⟨df, hdf, by linarith⟩
  have huniq : ∀ x : S.BaseBox,
      ∃! s : ℝ, s ∈ Icc (-S.b_box) S.b_box ∧
        S.lenY (S.elemPow γ i) x s - S.lenX (S.elemPow γ i) x s = 0 := by
    intro x
    have hδ_le_cb : δ ≤ S.c_ref * S.b_box := min_le_right _ _
    have hlo : S.lenY (S.elemPow γ i) x (-S.b_box) - S.lenX (S.elemPow γ i) x (-S.b_box) ≤ 0 := by
      have hv := hval x (-S.b_box) ⟨le_rfl, by linarith [S.hb_pos]⟩
      have habs := abs_sub_le_iff.mp hv
      linarith [S.h_ref_lower_end x]
    have hhi : 0 ≤ S.lenY (S.elemPow γ i) x S.b_box - S.lenX (S.elemPow γ i) x S.b_box := by
      have hv := hval x S.b_box ⟨by linarith [S.hb_pos], le_rfl⟩
      have habs := abs_sub_le_iff.mp hv
      linarith [S.h_ref_upper_end x]
    exact transverse_zero_unique_on_Icc S.hb_pos S.hc_ref_pos (hcont x) (hderiv_ge x) hlo hhi
  refine ⟨hlenX, hderiv_ge, ?_⟩
  choose φ hφ_prop hφ_uniq using huniq
  refine ⟨φ, fun x => (hφ_prop x).1, fun x s hs => ?_⟩
  constructor
  · intro hz
    exact hφ_uniq x s ⟨hs, hz⟩
  · intro hEq
    rw [hEq]
    exact (hφ_prop x).2

end MarkedLengthMaps
