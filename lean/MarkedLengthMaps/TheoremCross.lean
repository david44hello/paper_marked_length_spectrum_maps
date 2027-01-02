-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedLengthMaps.Defs
public import MarkedLengthMaps.TheoremTools
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Theorem V (`main:cross` parts (1) and (2): Corollary `fixedexit`)

Proves:
1. Elementary properties of `exitRamp a s` (`exitRamp_eq_zero`, `exitRamp_eq_one`,
   `exitRamp_mem_Icc`).
2. `exists_horizon_double_log_small`: explicit double-exponential horizon `H_a ≥ 1` making
   `A / doubleLogDenom H_a M₀ ≤ δ`.
3. `theorem_V_part1_exit_probability`: Theorem V(1) (`main:cross`(1)), directly invoking
   Theorem VI(2) (`theorem_VI_part2_confined_exit`) on `exitRamp a (σ * beta ·)` and
   subtracting from the two-cap mass `≥ 2 c_cap D_X`.
4. `theorem_V_part2_level_crossings`: Theorem V(2) (`main:cross`(2)), splitting
   `J ⊂ {a ≤ |s| ≤ b}` into positive and negative parts and combining the coarea/FTC bounds.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MarkedLengthMaps

/-! ## Elementary properties of `exitRamp` and explicit horizon selection -/

theorem exitRamp_eq_zero {a s : ℝ} (ha : 0 < a) (hs : s ≤ a / 2) : exitRamp a s = 0 := by
  unfold exitRamp
  have hdiv : (s - a / 2) / (a / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hmin : min 1 ((s - a / 2) / (a / 2)) ≤ 0 := (min_le_right _ _).trans hdiv
  exact max_eq_left hmin

theorem exitRamp_eq_one {a s : ℝ} (ha : 0 < a) (hs : a ≤ s) : exitRamp a s = 1 := by
  unfold exitRamp
  have ha2 : 0 < a / 2 := by linarith
  have hdiv : 1 ≤ (s - a / 2) / (a / 2) := by
    rw [one_le_div ha2]
    linarith
  rw [min_eq_left hdiv]
  norm_num

theorem exitRamp_mem_Icc (a s : ℝ) : 0 ≤ exitRamp a s ∧ exitRamp a s ≤ 1 := by
  unfold exitRamp
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Explicit horizon selection: for any `M₀ ≥ 1`, `A ≥ 0`, and `δ > 0`, there exists `H ≥ 1`
such that `A / doubleLogDenom H M₀ ≤ δ`. -/
theorem exists_horizon_double_log_small {M₀ A δ : ℝ} (hM₀ : 1 ≤ M₀) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ H : ℝ, 1 ≤ H ∧ A / doubleLogDenom H M₀ ≤ δ := by
  let H₀ : ℝ := 1 + Real.log M₀
  have hH₀_ge : 1 ≤ H₀ := by linarith [Real.log_nonneg hM₀]
  have hH₀_pos : 0 < H₀ := by linarith
  let L : ℝ := A / δ + 1
  have hL_pos : 0 < L := by
    have : 0 ≤ A / δ := div_nonneg hA hδ.le
    linarith
  let H : ℝ := H₀ * Real.exp (Real.exp L)
  have hH_ge_one : 1 ≤ H := by
    have hexp1 : 1 ≤ Real.exp (Real.exp L) := Real.one_le_exp (Real.exp_pos L).le
    nlinarith
  have hratio : H / H₀ = Real.exp (Real.exp L) := by
    dsimp only [H]
    field_simp [hH₀_pos.ne']
  have hdenom_ge : L ≤ doubleLogDenom H M₀ := by
    unfold doubleLogDenom
    change L ≤ Real.log (2 + Real.log (1 + H / H₀))
    rw [hratio]
    have hlog1 : Real.exp L ≤ Real.log (1 + Real.exp (Real.exp L)) := by
      have h1 : Real.exp (Real.exp L) ≤ 1 + Real.exp (Real.exp L) := by linarith
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlog2 : L ≤ Real.log (2 + Real.log (1 + Real.exp (Real.exp L))) := by
      have h1 : Real.exp L ≤ 2 + Real.log (1 + Real.exp (Real.exp L)) := by linarith
      have h2 := Real.log_le_log (Real.exp_pos L) h1
      rwa [Real.log_exp] at h2
    exact hlog2
  have hdenom_pos : 0 < doubleLogDenom H M₀ := lt_of_lt_of_le hL_pos hdenom_ge
  refine ⟨H, hH_ge_one, ?_⟩
  rw [div_le_iff₀ hdenom_pos]
  have h1 : A ≤ δ * L := by
    dsimp only [L]
    have : δ * (A / δ) = A := mul_div_cancel₀ A hδ.ne'
    linarith
  nlinarith

/-- Core exit probability estimate for a fixed sign `σ ∈ {1, -1}` and threshold `0 < a < b`:
invokes `theorem_VI_part2_confined_exit` directly on `exitRamp a (σ * beta ·)` and subtracts
from the two-cap mass `≥ 2 c_cap D_X`. -/
theorem exit_prob_for_sign (S : LevelCrossingSetting) {σ a : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (hab : a < S.b) :
    letI := S.measSM
    ∃ H : ℝ, 0 < H ∧
      S.c_cap * S.angDetExcess ≤
        (S.μ {v : S.SM | S.b ≤ σ * S.beta v ∧
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ σ * S.beta (S.flow t v) < a}).toReal := by
  let _ := S.measSM
  let _ := S.probSM
  let _ := S.probZeta
  obtain ⟨C_nbhd, cfg, hC_nbhd, hcfg_p, hcfg_le⟩ := S.ramp_confined σ a hσ ha hab
  obtain ⟨C_exit, hC_exit_pos, hconfined⟩ := theorem_VI_part2_confined_exit cfg
  -- Choose H using C_exit * C_nbhd and S.c_cap (independent of S.angDetExcess!), using cfg.p ≤ C_nbhd * D_X.
  have hA_nn : 0 ≤ C_exit * C_nbhd := mul_nonneg hC_exit_pos.le hC_nbhd
  obtain ⟨H, hH_ge_one, hH_ratio⟩ :=
    exists_horizon_double_log_small cfg.hM₀_ge_one hA_nn S.hc_cap_pos
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one hH_ge_one
  have hdenom_pos : 0 < doubleLogDenom H cfg.M₀ := by
    unfold doubleLogDenom
    have hlogM : 0 ≤ Real.log cfg.M₀ := Real.log_nonneg cfg.hM₀_ge_one
    have hH0 : 0 < 1 + Real.log cfg.M₀ := by linarith
    have hrat : 0 < H / (1 + Real.log cfg.M₀) := div_pos hH_pos hH0
    have hlog1 : 0 < Real.log (1 + H / (1 + Real.log cfg.M₀)) := Real.log_pos (by linarith)
    exact Real.log_pos (by linarith)
  have hH_small : C_exit * cfg.p / doubleLogDenom H cfg.M₀ ≤ S.c_cap * S.angDetExcess := by
    have h1 : C_exit * cfg.p ≤ C_exit * (C_nbhd * S.angDetExcess) :=
      mul_le_mul_of_nonneg_left hcfg_p hC_exit_pos.le
    have h2 : C_exit * cfg.p / doubleLogDenom H cfg.M₀ ≤
        (C_exit * C_nbhd / doubleLogDenom H cfg.M₀) * S.angDetExcess := by
      have hrew : C_exit * (C_nbhd * S.angDetExcess) / doubleLogDenom H cfg.M₀ =
          (C_exit * C_nbhd / doubleLogDenom H cfg.M₀) * S.angDetExcess := by ring
      rw [← hrew]
      exact div_le_div_of_nonneg_right h1 hdenom_pos.le
    have h3 : (C_exit * C_nbhd / doubleLogDenom H cfg.M₀) * S.angDetExcess ≤
        S.c_cap * S.angDetExcess :=
      mul_le_mul_of_nonneg_right hH_ratio S.angDetExcess_pos.le
    exact h2.trans h3
  refine ⟨H, hH_pos, ?_⟩
  let TwoCap : Set (S.SM × S.SM) := {vw | S.b ≤ σ * S.beta vw.1 ∧ σ * S.beta vw.2 ≤ -S.b}
  let ExitSet : Set S.SM :=
    {v | S.b ≤ σ * S.beta v ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ σ * S.beta (S.flow t v) < a}
  let StaySet : Set (S.SM × S.SM) :=
    {vw | (∀ t : ℝ, 0 ≤ t → t ≤ H → exitRamp a (σ * S.beta (S.flow t vw.1)) = 1) ∧
          exitRamp a (σ * S.beta vw.2) = 0}
  -- Set inclusion: TwoCap ⊆ (ExitSet ×ˢ univ) ∪ StaySet.
  have hsub : TwoCap ⊆ (ExitSet ×ˢ (univ : Set S.SM)) ∪ StaySet := by
    intro vw hvw
    by_cases hex : ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ σ * S.beta (S.flow t vw.1) < a
    · exact Or.inl ⟨⟨hvw.1, hex⟩, trivial⟩
    · push Not at hex
      refine Or.inr ⟨?_, ?_⟩
      · intro t ht0 htH
        exact exitRamp_eq_one ha (hex t ht0 htH)
      · exact exitRamp_eq_zero ha (by linarith [hvw.2, hab, ha])
  have hmeas_union : S.ζ TwoCap ≤ S.ζ (ExitSet ×ˢ (univ : Set S.SM)) + S.ζ StaySet :=
    (measure_mono hsub).trans (measure_union_le _ _)
  rw [S.zeta_fst_le ExitSet (S.exit_event_meas σ a H hσ ha hab hH_pos)] at hmeas_union
  -- Bound S.ζ StaySet ≤ ENNReal.ofReal (c_cap * angDetExcess) via theorem_VI_part2_confined_exit.
  have hstay_toReal : (S.ζ StaySet).toReal ≤ S.c_cap * S.angDetExcess := by
    let _ := cfg.measSM
    let _ := cfg.probZeta
    have h1 := hcfg_le H hH_ge_one
    have hfin : cfg.ζ {vw : cfg.SM × cfg.SM |
        (∀ t : ℝ, 0 ≤ t → t ≤ H → cfg.g (cfg.flow t vw.1) = 1) ∧ cfg.g vw.2 = 0} ≠ ⊤ :=
      measure_ne_top cfg.ζ _
    have h2 : (S.ζ StaySet).toReal ≤
        (cfg.ζ {vw : cfg.SM × cfg.SM |
          (∀ t : ℝ, 0 ≤ t → t ≤ H → cfg.g (cfg.flow t vw.1) = 1) ∧ cfg.g vw.2 = 0}).toReal :=
      ENNReal.toReal_mono hfin h1
    exact h2.trans ((hconfined H hH_ge_one).trans hH_small)
  -- Convert ENNReal inequality to ℝ using finite probability measures.
  have htwo_le : 2 * S.c_cap * S.angDetExcess ≤ (S.ζ TwoCap).toReal := by
    have hfin : S.ζ TwoCap ≠ ⊤ := measure_ne_top S.ζ _
    have h := ENNReal.toReal_mono hfin (S.two_cap_mass σ hσ)
    rwa [ENNReal.toReal_ofReal (by linarith [mul_pos S.hc_cap_pos S.angDetExcess_pos])] at h
  have hsum_le : (S.ζ TwoCap).toReal ≤ (S.μ ExitSet).toReal + (S.ζ StaySet).toReal := by
    have hfin1 : S.μ ExitSet ≠ ⊤ := measure_ne_top S.μ _
    have hfin2 : S.ζ StaySet ≠ ⊤ := measure_ne_top S.ζ _
    have hfin_add : S.μ ExitSet + S.ζ StaySet ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩
    have h := ENNReal.toReal_mono hfin_add hmeas_union
    rwa [ENNReal.toReal_add hfin1 hfin2] at h
  linarith

/-- **Theorem V(1) (`main:cross`(1) / Corollary `fixedexit`, first part)**:
Suppose the marking is not isometric (`e_excess > 0`). There exists `b > 0` such that for each
`0 < a < b` there exist `c_a > 0` and `H_a > 0` such that for either sign `σ ∈ {1, -1}`,
the set of `v ∈ SM` with `σ β(v) ≥ b` whose orbit reaches `σ β < a` within time `H_a` has
probability at least `c_a * e_excess`. -/
theorem theorem_V_part1_exit_probability (S : LevelCrossingSetting) :
    letI := S.measSM
    ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a < b →
      ∃ c_a H_a : ℝ, 0 < c_a ∧ 0 < H_a ∧
        ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          c_a * S.energyExcess ≤
            (S.μ {v : S.SM | b ≤ σ * S.beta v ∧
              ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_a ∧ σ * S.beta (S.flow t v) < a}).toReal := by
  let _ := S.measSM
  let _ := S.probSM
  refine ⟨S.b, S.hb_pos, fun a ha hab => ?_⟩
  obtain ⟨H_pos, hH_pos, hprob_pos⟩ := exit_prob_for_sign S (Or.inl rfl) ha hab
  obtain ⟨H_neg, hH_neg, hprob_neg⟩ := exit_prob_for_sign S (Or.inr rfl) ha hab
  let H_a : ℝ := max H_pos H_neg
  have hHa_pos : 0 < H_a := lt_of_lt_of_le hH_pos (le_max_left _ _)
  let c_a : ℝ := S.c_cap / S.c_ed
  have hca_pos : 0 < c_a := div_pos S.hc_cap_pos S.hc_ed
  refine ⟨c_a, H_a, hca_pos, hHa_pos, fun σ hσ => ?_⟩
  have hca_le : c_a * S.energyExcess ≤ S.c_cap * S.angDetExcess := by
    dsimp only [c_a]
    rw [div_mul_eq_mul_div, div_le_iff₀ S.hc_ed]
    have := mul_le_mul_of_nonneg_left S.energy_le_D S.hc_cap_pos.le
    linarith
  rcases hσ with rfl | rfl
  · have hsub :
        {v : S.SM | S.b ≤ 1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_pos ∧ 1 * S.beta (S.flow t v) < a} ⊆
        {v : S.SM | S.b ≤ 1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_a ∧ 1 * S.beta (S.flow t v) < a} := by
      rintro v ⟨hv1, t, ht0, htH, hv2⟩
      exact ⟨hv1, t, ht0, htH.trans (le_max_left _ _), hv2⟩
    have hmono : (S.μ {v : S.SM | S.b ≤ 1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_pos ∧ 1 * S.beta (S.flow t v) < a}).toReal ≤
        (S.μ {v : S.SM | S.b ≤ 1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_a ∧ 1 * S.beta (S.flow t v) < a}).toReal :=
      ENNReal.toReal_mono (measure_ne_top S.μ _) (measure_mono hsub)
    exact hca_le.trans (hprob_pos.trans hmono)
  · have hsub :
        {v : S.SM | S.b ≤ -1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_neg ∧ -1 * S.beta (S.flow t v) < a} ⊆
        {v : S.SM | S.b ≤ -1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_a ∧ -1 * S.beta (S.flow t v) < a} := by
      rintro v ⟨hv1, t, ht0, htH, hv2⟩
      exact ⟨hv1, t, ht0, htH.trans (le_max_right _ _), hv2⟩
    have hmono : (S.μ {v : S.SM | S.b ≤ -1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_neg ∧ -1 * S.beta (S.flow t v) < a}).toReal ≤
        (S.μ {v : S.SM | S.b ≤ -1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_a ∧ -1 * S.beta (S.flow t v) < a}).toReal :=
      ENNReal.toReal_mono (measure_ne_top S.μ _) (measure_mono hsub)
    exact hca_le.trans (hprob_neg.trans hmono)

/-- **Theorem V(2) (`main:cross`(2) / Corollary `fixedexit`, second part)**:
For each `0 < a < b` there exists `c_a > 0` such that for every Borel set
`J ⊂ {s : ℝ | a ≤ |s| ∧ |s| ≤ b}` and either sign `σ ∈ {1, -1}`,
`∫ v in {v | β(v) ∈ J}, max (σ * β_dot(v)) 0 dμ ≥ c_a * e_excess * |J|`. -/
theorem theorem_V_part2_level_crossings (S : LevelCrossingSetting) :
    letI := S.measSM
    ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a < b →
      ∃ c_a : ℝ, 0 < c_a ∧
        ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
          ∀ (J : Set ℝ), MeasurableSet J → (∀ s ∈ J, a ≤ |s| ∧ |s| ≤ b) →
            c_a * S.energyExcess * (volume J).toReal ≤
              ∫ v in {v : S.SM | S.beta v ∈ J}, posPart (σ * S.betaDot v) ∂S.μ := by
  let _ := S.measSM
  let _ := S.probSM
  refine ⟨S.b, S.hb_pos, fun a ha hab => ?_⟩
  obtain ⟨H_pos, hH_pos, hprob_pos⟩ := exit_prob_for_sign S (Or.inl rfl) ha hab
  obtain ⟨H_neg, hH_neg, hprob_neg⟩ := exit_prob_for_sign S (Or.inr rfl) ha hab
  let c_a : ℝ := S.coareaConst a * (S.c_cap / S.c_ed)
  have hca_pos : 0 < c_a :=
    mul_pos (S.coareaConst_pos a ha hab) (div_pos S.hc_cap_pos S.hc_ed)
  refine ⟨c_a, hca_pos, fun σ hσ J hJm hJsub => ?_⟩
  -- Split J into Jp = J ∩ [a, b] and Jn = J ∩ [-b, -a].
  let Jp : Set ℝ := J ∩ Icc a S.b
  let Jn : Set ℝ := J ∩ Icc (-S.b) (-a)
  have hJp_m : MeasurableSet Jp := hJm.inter measurableSet_Icc
  have hJn_m : MeasurableSet Jn := hJm.inter measurableSet_Icc
  have hJ_union : J = Jp ∪ Jn := by
    ext s
    constructor
    · intro hs
      obtain ⟨hlo, hhi⟩ := hJsub s hs
      rcases le_total 0 s with h0 | h0
      · rw [abs_of_nonneg h0] at hlo hhi
        exact Or.inl ⟨hs, hlo, hhi⟩
      · rw [abs_of_nonpos h0] at hlo hhi
        exact Or.inr ⟨hs, by linarith, by linarith⟩
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hJ_disj : Disjoint Jp Jn := by
    rw [Set.disjoint_left]
    rintro s ⟨_, hsa, _⟩ ⟨_, _, hsna⟩
    linarith
  -- Both Jp and Jn have finite Lebesgue measure (bounded in [-b, b]).
  have hJp_fin : volume Jp ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (inter_subset_right : Jp ⊆ Icc a S.b))
  have hJn_fin : volume Jn ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono (inter_subset_right : Jn ⊆ Icc (-S.b) (-a)))
  have hvol_add : (volume J).toReal = (volume Jp).toReal + (volume Jn).toReal := by
    rw [hJ_union, measure_union hJ_disj hJn_m, ENNReal.toReal_add hJp_fin hJn_fin]
  -- Helper: either sign σ has the same integral on any measurable set K ⊂ ℝ.
  have hflux_sign : ∀ K : Set ℝ, MeasurableSet K →
      (∫ v in {v : S.SM | S.beta v ∈ K}, posPart (σ * S.betaDot v) ∂S.μ) =
        ∫ v in {v : S.SM | S.beta v ∈ K}, posPart (S.betaDot v) ∂S.μ := by
    intro K hKm
    rcases hσ with rfl | rfl
    · simp only [one_mul]
    · simp only [neg_one_mul]
      exact (S.one_sided_flux_eq K hKm).symm
  -- Lower bound on Jp using σ' = 1 (exit from +b down to +a).
  have hbound_p : c_a * S.energyExcess * (volume Jp).toReal ≤
      ∫ v in {v : S.SM | S.beta v ∈ Jp}, posPart (σ * S.betaDot v) ∂S.μ := by
    have hfg := S.flux_ge_of_exit 1 a H_pos Jp (Or.inl rfl) ha hab hH_pos hJp_m
      (fun s hs => by simp only [one_mul]; exact hs.2)
    have hrew_int :
        (∫ v in {v : S.SM | S.beta v ∈ Jp}, posPart (-(1 : ℝ) * S.betaDot v) ∂S.μ) =
          ∫ v in {v : S.SM | S.beta v ∈ Jp}, posPart (σ * S.betaDot v) ∂S.μ := by
      rw [hflux_sign Jp hJp_m]
      simp only [neg_one_mul]
      exact (S.one_sided_flux_eq Jp hJp_m).symm
    rw [hrew_int] at hfg
    have hcoef : c_a * S.energyExcess ≤
        S.coareaConst a *
          (S.μ {v : S.SM | S.b ≤ 1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_pos ∧ 1 * S.beta (S.flow t v) < a}).toReal := by
      have h1 : (S.c_cap / S.c_ed) * S.energyExcess ≤ S.c_cap * S.angDetExcess := by
        rw [div_mul_eq_mul_div, div_le_iff₀ S.hc_ed]
        have := mul_le_mul_of_nonneg_left S.energy_le_D S.hc_cap_pos.le
        linarith
      have h2 := h1.trans hprob_pos
      have h3 := mul_le_mul_of_nonneg_left h2 (S.coareaConst_pos a ha hab).le
      dsimp only [c_a]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (ENNReal.toReal_nonneg (a := volume Jp))
    exact hmul.trans hfg
  -- Lower bound on Jn using σ' = -1 (exit from -b up to -a).
  have hbound_n : c_a * S.energyExcess * (volume Jn).toReal ≤
      ∫ v in {v : S.SM | S.beta v ∈ Jn}, posPart (σ * S.betaDot v) ∂S.μ := by
    have hfg := S.flux_ge_of_exit (-1) a H_neg Jn (Or.inr rfl) ha hab hH_neg hJn_m
      (fun s hs => by
        obtain ⟨h1, h2⟩ := hs.2
        exact ⟨by linarith, by linarith⟩)
    have hrew_int :
        (∫ v in {v : S.SM | S.beta v ∈ Jn}, posPart (-(-1 : ℝ) * S.betaDot v) ∂S.μ) =
          ∫ v in {v : S.SM | S.beta v ∈ Jn}, posPart (σ * S.betaDot v) ∂S.μ := by
      rw [hflux_sign Jn hJn_m]
      simp
    rw [hrew_int] at hfg
    have hcoef : c_a * S.energyExcess ≤
        S.coareaConst a *
          (S.μ {v : S.SM | S.b ≤ -1 * S.beta v ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_neg ∧ -1 * S.beta (S.flow t v) < a}).toReal := by
      have h1 : (S.c_cap / S.c_ed) * S.energyExcess ≤ S.c_cap * S.angDetExcess := by
        rw [div_mul_eq_mul_div, div_le_iff₀ S.hc_ed]
        have := mul_le_mul_of_nonneg_left S.energy_le_D S.hc_cap_pos.le
        linarith
      have h2 := h1.trans hprob_neg
      have h3 := mul_le_mul_of_nonneg_left h2 (S.coareaConst_pos a ha hab).le
      dsimp only [c_a]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (ENNReal.toReal_nonneg (a := volume Jn))
    exact hmul.trans hfg
  -- Add the two disjoint set integrals.
  have hpre_eq : {v : S.SM | S.beta v ∈ J} =
      {v : S.SM | S.beta v ∈ Jp} ∪ {v : S.SM | S.beta v ∈ Jn} := by
    ext v; simp [hJ_union]
  have hpre_disj : Disjoint {v : S.SM | S.beta v ∈ Jp} {v : S.SM | S.beta v ∈ Jn} := by
    rw [Set.disjoint_left]
    intro v hvp hvn
    exact Set.disjoint_left.mp hJ_disj hvp hvn
  have hpre_n_m : MeasurableSet {v : S.SM | S.beta v ∈ Jn} := S.beta_measurable hJn_m
  rw [hpre_eq, setIntegral_union hpre_disj hpre_n_m (S.flux_integrable σ Jp hσ hJp_m)
      (S.flux_integrable σ Jn hσ hJn_m), hvol_add]
  linarith

end MarkedLengthMaps
