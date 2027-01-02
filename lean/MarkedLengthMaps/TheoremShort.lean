-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedLengthMaps.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Theorem III (`main:short` / `chordexistence`, `chordsmooth`, `uniformposition`, `loggradient`)

Proves:
1. `minimizer_ae_unique_of_midpoint_strict_convex`: strict CAT(0)/negative-curvature midpoint
   convexity of `Q_t` implies uniqueness of minimizers up to `ν`-null sets.
2. `uniform_position_bootstrap`: Young's inequality + quadratic bootstrap from
   `c_pos * t^2 * M^2 + c_I * I ≤ C_pos * t^4 * M + C_cross * t^3 * √I` yields `M ≤ C * t^2`.
3. `log_gradient_absorption`: absorption of `C_osc2 * R * D_t ≤ (1/2) D_t` yields
   `D_t / t ≤ 2 * C_osc1 * t^2 * log(1/t)` and hence `|dj_t - P dF| ≤ C * t^2 * log(1/t)`.
4. `theorem_III_short_minimizer`: Theorem III (`main:short`) of the paper.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MarkedLengthMaps

/-- Strict CAT(0) midpoint convexity implies uniqueness of `Q_t`-minimizers up to `ν`-null sets. -/
theorem minimizer_ae_unique_of_midpoint_strict_convex (S : ShortChordSetting)
    {t : ℝ} (ht : 0 < t) {g₁ g₂ : S.Map}
    (hg₁ : ∀ g : S.Map, S.quadEnergy t g₁ ≤ S.quadEnergy t g)
    (hg₂ : ∀ g : S.Map, S.quadEnergy t g₂ ≤ S.quadEnergy t g) :
    letI := S.measM
    ∀ᵐ x ∂S.ν, S.evalBase g₁ x = S.evalBase g₂ x := by
  let _ := S.measM
  let _ := S.probM
  let _ := S.distY
  have hmid := S.midpoint_convex t g₁ g₂ ht
  have hmin1 : S.quadEnergy t g₁ ≤ S.quadEnergy t (S.midMap g₁ g₂) := hg₁ _
  have hmin2 : S.quadEnergy t g₂ ≤ S.quadEnergy t (S.midMap g₁ g₂) := hg₂ _
  have hmul_le : S.convConst t * ∫ x, (dist (S.evalBase g₁ x) (S.evalBase g₂ x)) ^ 2 ∂S.ν ≤ 0 := by
    linarith
  have hint_le : ∫ x, (dist (S.evalBase g₁ x) (S.evalBase g₂ x)) ^ 2 ∂S.ν ≤ 0 :=
    nonpos_of_mul_nonpos_right hmul_le (S.convConst_pos t ht)
  have hnn : 0 ≤ᵐ[S.ν] fun x => (dist (S.evalBase g₁ x) (S.evalBase g₂ x)) ^ 2 :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hint_ge : 0 ≤ ∫ x, (dist (S.evalBase g₁ x) (S.evalBase g₂ x)) ^ 2 ∂S.ν :=
    integral_nonneg fun _ => sq_nonneg _
  have hint_eq : ∫ x, (dist (S.evalBase g₁ x) (S.evalBase g₂ x)) ^ 2 ∂S.ν = 0 :=
    le_antisymm hint_le hint_ge
  have hzero_ae : (fun x => (dist (S.evalBase g₁ x) (S.evalBase g₂ x)) ^ 2) =ᵐ[S.ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (S.distSq_integrable g₁ g₂)).mp hint_eq
  filter_upwards [hzero_ae] with x hx
  have hd0 : dist (S.evalBase g₁ x) (S.evalBase g₂ x) = 0 := by
    have : (dist (S.evalBase g₁ x) (S.evalBase g₂ x)) ^ 2 = 0 := hx
    exact sq_eq_zero_iff.mp this
  exact dist_eq_zero.mp hd0

/-- Young's inequality + quadratic bootstrap from `uniformposition`:
from `c_pos * t^2 * M^2 + c_I * I ≤ C_pos * t^4 * M + C_cross * t^3 * √I` with `t > 0`,
`M ≥ 0`, `I ≥ 0`, `c_pos > 0`, `c_I > 0`, deduce `M ≤ (1 + C_pos / c_pos + C_cross^2 / (4 c_I c_pos)) * t^2`. -/
theorem uniform_position_bootstrap {t M I c_pos c_I C_pos C_cross : ℝ}
    (ht : 0 < t) (_hM : 0 ≤ M) (hI : 0 ≤ I)
    (hc_pos : 0 < c_pos) (hc_I : 0 < c_I) (hC_pos : 0 ≤ C_pos) (_hC_cross : 0 ≤ C_cross)
    (hineq : c_pos * t ^ 2 * M ^ 2 + c_I * I ≤
      C_pos * t ^ 4 * M + C_cross * t ^ 3 * Real.sqrt I) :
    M ≤ (1 + C_pos / c_pos + C_cross ^ 2 / (4 * c_I * c_pos)) * t ^ 2 := by
  -- Young's inequality: C_cross * t^3 * √I ≤ c_I * I + (C_cross^2 / (4 * c_I)) * t^6.
  have hyoung : C_cross * t ^ 3 * Real.sqrt I ≤
      c_I * I + (C_cross ^ 2 / (4 * c_I)) * t ^ 6 := by
    have hsq : 0 ≤ (2 * c_I * Real.sqrt I - C_cross * t ^ 3) ^ 2 := sq_nonneg _
    have hrt : (Real.sqrt I) ^ 2 = I := Real.sq_sqrt hI
    have h4 : 4 * c_I * (C_cross * t ^ 3 * Real.sqrt I) ≤
        4 * c_I ^ 2 * I + C_cross ^ 2 * t ^ 6 := by
      nlinarith
    have h4pos : 0 < 4 * c_I := by linarith
    have hdiv : C_cross * t ^ 3 * Real.sqrt I ≤
        (4 * c_I ^ 2 * I + C_cross ^ 2 * t ^ 6) / (4 * c_I) :=
      (le_div_iff₀ h4pos).mpr (by nlinarith)
    have hrew : (4 * c_I ^ 2 * I + C_cross ^ 2 * t ^ 6) / (4 * c_I) =
        c_I * I + (C_cross ^ 2 / (4 * c_I)) * t ^ 6 := by
      field_simp [hc_I.ne']
    linarith
  have hquad : c_pos * t ^ 2 * M ^ 2 ≤
      C_pos * t ^ 4 * M + (C_cross ^ 2 / (4 * c_I)) * t ^ 6 := by
    linarith
  -- Divide out t^2 > 0: c_pos * M^2 ≤ C_pos * t^2 * M + (C_cross^2 / (4 * c_I)) * t^4.
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht
  have hdiv_t2 : c_pos * M ^ 2 ≤ C_pos * t ^ 2 * M + (C_cross ^ 2 / (4 * c_I)) * t ^ 4 := by
    have h1 : t ^ 2 * (c_pos * M ^ 2) ≤
        t ^ 2 * (C_pos * t ^ 2 * M + (C_cross ^ 2 / (4 * c_I)) * t ^ 4) := by
      linarith
    exact le_of_mul_le_mul_left h1 ht2_pos
  -- Case split on M ≤ t^2 vs t^2 ≤ M.
  rcases le_total M (t ^ 2) with hle | hge
  · have hA : 1 ≤ 1 + C_pos / c_pos + C_cross ^ 2 / (4 * c_I * c_pos) := by
      have : 0 ≤ C_pos / c_pos := by positivity
      have : 0 ≤ C_cross ^ 2 / (4 * c_I * c_pos) := by positivity
      linarith
    nlinarith
  · have hM_pos : 0 < M := lt_of_lt_of_le ht2_pos hge
    have hlin : c_pos * M ^ 2 ≤ (C_pos + C_cross ^ 2 / (4 * c_I)) * t ^ 2 * M := by
      have hK_nn : 0 ≤ C_cross ^ 2 / (4 * c_I) := by positivity
      have hmul : (C_cross ^ 2 / (4 * c_I)) * t ^ 4 ≤
          (C_cross ^ 2 / (4 * c_I)) * t ^ 2 * M := by
        have h1 : (C_cross ^ 2 / (4 * c_I) * t ^ 2) * t ^ 2 ≤
            (C_cross ^ 2 / (4 * c_I) * t ^ 2) * M :=
          mul_le_mul_of_nonneg_left hge (mul_nonneg hK_nn (sq_nonneg t))
        have h2 : (C_cross ^ 2 / (4 * c_I) * t ^ 2) * t ^ 2 = (C_cross ^ 2 / (4 * c_I)) * t ^ 4 := by
          ring
        linarith
      linarith
    have hdiv_M : c_pos * M ≤ (C_pos + C_cross ^ 2 / (4 * c_I)) * t ^ 2 := by
      have h1 : M * (c_pos * M) ≤ M * ((C_pos + C_cross ^ 2 / (4 * c_I)) * t ^ 2) := by
        nlinarith
      exact le_of_mul_le_mul_left h1 hM_pos
    have hM_le : M ≤ (C_pos / c_pos + C_cross ^ 2 / (4 * c_I * c_pos)) * t ^ 2 := by
      rw [← mul_le_mul_iff_right₀ hc_pos]
      have hrew : c_pos * ((C_pos / c_pos + C_cross ^ 2 / (4 * c_I * c_pos)) * t ^ 2) =
          (C_pos + C_cross ^ 2 / (4 * c_I)) * t ^ 2 := by
        field_simp [hc_pos.ne', hc_I.ne']
      rw [hrew]
      exact hdiv_M
    nlinarith

/-- Absorption estimate from `loggradient`: from `D_t ≤ C_osc1 * t^3 * log(1/t) + C_osc2 * R * D_t`
with `C_osc2 * R ≤ 1/2`, deduce `D_t / t ≤ 2 * C_osc1 * t^2 * log(1/t)`. -/
theorem log_gradient_absorption {t D C_osc1 C_osc2 R : ℝ}
    (ht : 0 < t) (hD : 0 ≤ D) (habsorb : C_osc2 * R ≤ 1 / 2)
    (hineq : D ≤ C_osc1 * t ^ 3 * Real.log (1 / t) + C_osc2 * R * D) :
    D / t ≤ 2 * C_osc1 * t ^ 2 * Real.log (1 / t) := by
  have h1 : (1 / 2 : ℝ) * D ≤ C_osc1 * t ^ 3 * Real.log (1 / t) := by nlinarith
  have h2 : D ≤ 2 * C_osc1 * t ^ 3 * Real.log (1 / t) := by linarith
  rw [div_le_iff₀ ht]
  linarith

/-- **Theorem III (`main:short` / Theorems `chordexistence`, `chordsmooth`, `uniformposition`,
and `loggradient`)**:
For every `t > 0`, `Q_t` has a minimizer `j_t` which is unique up to `ν`-null sets and smooth;
moreover there exist `C > 0` and `t₀ ∈ (0, 1)` such that for every `0 < t ≤ t₀` and every `x : X`,
`d_Y(j_t(x), F(x)) ≤ C * t^2` and `|dj_t(x) - P_{F j_t} dF(x)| ≤ C * t^2 * log(1/t)`. -/
theorem theorem_III_short_minimizer (S : ShortChordSetting) :
    letI := S.measM
    letI := S.distY
    (∀ t : ℝ, 0 < t →
      (∀ g : S.Map, S.quadEnergy t (S.minimizer t) ≤ S.quadEnergy t g) ∧
      S.IsSmooth (S.minimizer t) ∧
      (∀ g : S.Map, (∀ h : S.Map, S.quadEnergy t g ≤ S.quadEnergy t h) →
        ∀ᵐ x ∂S.ν, S.evalBase g x = S.evalBase (S.minimizer t) x)) ∧
    ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ t₀ < 1 ∧
      ∀ (t : ℝ), 0 < t → t ≤ t₀ →
        (∀ x : S.X, dist (S.evalLift (S.minimizer t) x) (S.evalLift S.harmonicMap x) ≤ C * t ^ 2) ∧
        (∀ x : S.X, S.diffErrAt t x ≤ C * t ^ 2 * Real.log (1 / t)) := by
  let _ := S.measM
  let _ := S.probM
  let _ := S.distY
  constructor
  · intro t ht
    refine ⟨fun g => S.minimizer_isMin t g ht, S.minimizer_smooth t ht, fun g hg => ?_⟩
    exact minimizer_ae_unique_of_midpoint_strict_convex S ht hg (fun h => S.minimizer_isMin t h ht)
  · let A : ℝ := 1 + S.C_pos / S.c_pos + S.C_cross ^ 2 / (4 * S.c_I * S.c_pos)
    have hlog_t0_pos : 0 < Real.log (1 / S.t₀) := by
      apply Real.log_pos
      rw [one_lt_div S.ht₀_pos]
      exact S.ht₀_lt_one
    let C_grad_tot : ℝ := S.C_grad * (A / Real.log (1 / S.t₀) + 2 * S.C_osc1)
    let C : ℝ := max A C_grad_tot
    have hA_pos : 0 < A := by
      dsimp only [A]
      have h1 : 0 ≤ S.C_pos / S.c_pos := div_nonneg S.hC_pos S.hc_pos.le
      have h2 : 0 ≤ S.C_cross ^ 2 / (4 * S.c_I * S.c_pos) :=
        div_nonneg (sq_nonneg _) (by nlinarith [S.hc_I, S.hc_pos])
      linarith
    have hC_pos : 0 < C := lt_of_lt_of_le hA_pos (le_max_left _ _)
    refine ⟨C, S.t₀, hC_pos, S.ht₀_pos, S.ht₀_lt_one, fun t ht ht_le => ?_⟩
    have hpos_bound : S.posSup t ≤ A * t ^ 2 :=
      uniform_position_bootstrap ht (S.posSup_nonneg t) (S.localDir_nonneg t)
        S.hc_pos S.hc_I S.hC_pos S.hC_cross (S.pos_bootstrap_ineq t ht ht_le)
    have hlog_ge : Real.log (1 / S.t₀) ≤ Real.log (1 / t) := by
      apply Real.log_le_log (div_pos zero_lt_one S.ht₀_pos)
      exact one_div_le_one_div_of_le ht ht_le
    have hlog_pos : 0 < Real.log (1 / t) := lt_of_lt_of_le hlog_t0_pos hlog_ge
    have hosc_bound : S.oscD t / t ≤ 2 * S.C_osc1 * t ^ 2 * Real.log (1 / t) :=
      log_gradient_absorption ht (S.oscD_nonneg t) S.h_absorb (S.osc_absorption_ineq t ht ht_le)
    constructor
    · intro x
      have h1 := S.dist_le_posSup t x ht ht_le
      have h2 : A * t ^ 2 ≤ C * t ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg t)
      exact h1.trans (hpos_bound.trans h2)
    · intro x
      have h1 := S.diffErr_le_osc t x ht ht_le
      have hpos_log : A * t ^ 2 ≤ (A / Real.log (1 / S.t₀)) * t ^ 2 * Real.log (1 / t) := by
        have hratio : 1 ≤ Real.log (1 / t) / Real.log (1 / S.t₀) :=
          (one_le_div hlog_t0_pos).mpr hlog_ge
        have hrew : (A / Real.log (1 / S.t₀)) * t ^ 2 * Real.log (1 / t) =
            A * t ^ 2 * (Real.log (1 / t) / Real.log (1 / S.t₀)) := by
          field_simp [hlog_t0_pos.ne']
        rw [hrew]
        have hnn : 0 ≤ A * t ^ 2 := by positivity
        nlinarith
      have hsum : S.posSup t + S.oscD t / t ≤
          (A / Real.log (1 / S.t₀) + 2 * S.C_osc1) * t ^ 2 * Real.log (1 / t) := by
        linarith
      have hmul : S.C_grad * (S.posSup t + S.oscD t / t) ≤
          C_grad_tot * t ^ 2 * Real.log (1 / t) := by
        have := mul_le_mul_of_nonneg_left hsum S.hC_grad
        dsimp only [C_grad_tot]
        linarith
      have hC_ge : C_grad_tot * t ^ 2 * Real.log (1 / t) ≤ C * t ^ 2 * Real.log (1 / t) := by
        have hnn : 0 ≤ t ^ 2 * Real.log (1 / t) := mul_nonneg (sq_nonneg t) hlog_pos.le
        have := mul_le_mul_of_nonneg_right (le_max_right A C_grad_tot) hnn
        linarith
      exact h1.trans (hmul.trans hC_ge)

end MarkedLengthMaps
