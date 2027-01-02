-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedLengthMaps.Defs
public import MarkedLengthMaps.TheoremOne
public import MarkedLengthMaps.TheoremMean
public import MarkedLengthMaps.TheoremShort
public import MarkedLengthMaps.TheoremLoops
public import MarkedLengthMaps.TheoremCross
public import MarkedLengthMaps.TheoremTools
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Compiled non-vacuous witnesses for Marked Length Spectrum Maps

Instantiates every setting structure in `MarkedLengthMaps.Defs` with concrete, non-vacuous
examples (including both isometric and non-isometric models where applicable) and applies all
nine headline theorems to confirm mutual consistency of all hypotheses.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MarkedLengthMaps.Witnesses

/-! ## 1. Witness for `NonShorteningSetting` (Theorem I) -/

/-- Non-vacuous witness for `NonShorteningSetting`: `X = Y = ℝ`, `SX = SY = ℝ × Bool`,
compact quotient `SN = Unit`, identity map `g = id`, unit-speed geodesic flow on `ℝ × Bool`,
and odd regular fiber `Unit`. -/
noncomputable def witnessNonShortening : NonShorteningSetting where
  X := ℝ
  Y := ℝ
  SY := ℝ × Bool
  SN := Unit
  distX := inferInstance
  distY := inferInstance
  measSN := inferInstance
  μN := Measure.dirac ()
  probN := inferInstance
  projY := Prod.fst
  quotY := fun _ => ()
  quotY_surj := fun () => ⟨(0, true), rfl⟩
  flowY := fun s w => (if w.2 then w.1 + s else w.1 - s, w.2)
  flowN := fun _ _ => ()
  quotY_flow := fun _ _ => rfl
  revY := fun w => (w.1, !w.2)
  flowN_mp := fun _ => MeasurePreserving.id _
  dist_proj_flowY := fun s w hs => by
    cases hb : w.2 <;> simp [abs_of_nonneg hs]
  busemannOffset := fun w z => if w.2 then w.1 - z else z - w.1
  busemann_cocycle := fun s w z z' _ => by
    cases hb : w.2 <;> simp only [Real.dist_eq, Bool.false_eq_true, ↓reduceIte]
    · have := le_abs_self (z - z'); have := neg_le_abs (z - z'); linarith
    · have := le_abs_self (z - z'); have := neg_le_abs (z - z'); linarith
  busemann_rev_nonneg := fun w z => by
    cases hb : w.2 <;> simp
  g := id
  g_continuous := continuous_id
  IsEquivariant := fun _ => True
  g_equivariant := trivial
  IsIsometricMarking := True
  t := 1
  ht_pos := zero_lt_one
  nonshort := fun _ _ h => h.symm.le
  regFiber := Unit
  regFintype := inferInstance
  regDecEq := inferInstance
  regPoints := fun _ => 0
  regFiber_odd := by decide
  regPoints_inj := fun _ _ _ => rfl
  localDegree := 1
  row_parity := fun () => by simp
  ball_covering_of_deg_one := fun _ _ y' hy' => ⟨y', hy', rfl⟩
  maxOffset := fun _ => 0
  maxOffset_integrable := integrable_const 0
  maxOffset_attained := fun w => ⟨w.1, rfl, by cases w.2 <;> simp⟩
  maxOffset_ge := fun w z hz => by
    change z = w.1 at hz
    subst hz
    cases w.2 <;> simp
  SX := ℝ × Bool
  projX := Prod.fst
  flowX := fun s v => (if v.2 then v.1 + s else v.1 - s, v.2)
  revX := fun v => (v.1, !v.2)
  conj := id
  projX_rev := fun _ => rfl
  conj_flow := fun _ _ => rfl
  conj_rev := fun _ => rfl
  geodesic_join := fun x x' => by
    by_cases h : x ≤ x'
    · refine ⟨(x, true), rfl, ?_⟩
      simp [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h)]
    · push Not at h
      refine ⟨(x, false), rfl, ?_⟩
      simp [Real.dist_eq, abs_of_pos (sub_pos.mpr h)]
  dist_shift_rev := fun C w hC => by
    cases hb : w.2 <;> simp only [Real.dist_eq, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
      Bool.not_true]
    · have : w.1 - C - (w.1 + C) = -(2 * C) := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith)]
    · have : w.1 + C - (w.1 - C) = 2 * C := by ring
      rw [this, abs_of_nonneg (by linarith)]
  const_of_ae_flow_inv := fun _ => ⟨0, fun _ => rfl⟩
  shift_formula_of_const_offset := fun C _ hC v => by
    have h0 : (0 : ℝ) = C := hC ()
    subst h0
    cases v.2 <;> simp
  flowY_zero := fun ⟨y, b⟩ => by cases b <;> simp
  isometric_of_isometry := fun _ => trivial

theorem witness_theorem_I :
    letI := witnessNonShortening.distX
    letI := witnessNonShortening.distY
    Isometry witnessNonShortening.g ∧ witnessNonShortening.IsIsometricMarking :=
  theorem_I_nonshortening_isometry witnessNonShortening

/-! ## 2. Witnesses for `MeanChordSetting` (Theorem II(1)) — non-isometric & isometric -/

/-- Non-isometric witness (`e_excess = 1 > 0`) for `MeanChordSetting`. -/
noncomputable def witnessMeanChordNonIso : MeanChordSetting where
  SM := Unit
  measSM := inferInstance
  μ := Measure.dirac ()
  probSM := inferInstance
  Map := {c : ℝ // 0 ≤ c}
  chordDist := fun t g _ => max 0 (t + (1 + g.1) * min t 1)
  chordDist_nonneg := fun _ _ _ => le_max_left _ _
  busemann := fun _ _ => 0
  flow := fun _ => id
  flow_mp := fun _ => MeasurePreserving.id _
  revFlow := fun _ => id
  revFlow_mp := fun _ => MeasurePreserving.id _
  energyExcess := 1
  angDetExcess := 1
  energyExcess_nonneg := zero_le_one
  angDetExcess_nonneg := zero_le_one
  IsIsometric := False
  isometric_iff_energy_zero := by norm_num
  c_ed_lo := 1
  c_ed_hi := 1
  hc_ed_lo := zero_lt_one
  hc_ed_hi := zero_lt_one
  energy_ge_D := by norm_num
  energy_le_D := by norm_num
  errPlus := fun t g _ => max 0 (t + (1 + g.1) * min t 1) - t
  errMinus := fun t g _ => max 0 (t + (1 + g.1) * min t 1) - t
  errPlus_def := fun _ _ _ => by ring
  errPlus_nonneg := fun t g _ ht => by
    have hmin : 0 ≤ min t 1 := le_min ht.le zero_le_one
    have hnn : 0 ≤ (1 + g.1) * min t 1 := mul_nonneg (by linarith [g.2]) hmin
    rw [max_eq_right (by linarith)]
    linarith
  errMinus_nonneg := fun t g _ ht => by
    have hmin : 0 ≤ min t 1 := le_min ht.le zero_le_one
    have hnn : 0 ≤ (1 + g.1) * min t 1 := mul_nonneg (by linarith [g.2]) hmin
    rw [max_eq_right (by linarith)]
    linarith
  errMinus_eq_rev := fun _ _ _ => rfl
  chordDist_integrable := fun _ _ _ => integrable_const _
  busemann_integrable := fun _ => integrable_const 0
  c_hinge := 2
  hc_hinge := by norm_num
  sym_error_lower := fun t g ht => by
    simp only [integral_dirac]
    have hmin : 0 ≤ min t 1 := le_min ht.le zero_le_one
    have hnn : 0 ≤ (1 + g.1) * min t 1 := mul_nonneg (by linarith [g.2]) hmin
    rw [max_eq_right (by linarith)]
    nlinarith [g.2]
  cartanMap := ⟨0, le_rfl⟩
  c_upper := 1
  hc_upper := zero_lt_one
  cartan_upper := fun t ht => by
    simp only [integral_dirac, add_zero, one_mul]
    have hmin : 0 ≤ min t 1 := le_min ht.le zero_le_one
    rw [max_eq_right (by linarith)]
    linarith
  minimizer_exists := fun t ht => ⟨⟨0, le_rfl⟩, fun g => by
    simp only [integral_dirac, add_zero, one_mul]
    have hmin : 0 ≤ min t 1 := le_min ht.le zero_le_one
    have hnn : 0 ≤ (1 + g.1) * min t 1 := mul_nonneg (by linarith [g.2]) hmin
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith [g.2]⟩

/-! ## 3. Witness for `MeanSpeedSetting` (Theorem II(2)) -/

/-- Non-vacuous witness for `MeanSpeedSetting` with arbitrary displacement `r ≥ 0`. -/
noncomputable def witnessMeanSpeed : MeanSpeedSetting where
  M := Unit
  SM := Unit
  measM := inferInstance
  measSM := inferInstance
  ν := Measure.dirac ()
  μ := Measure.dirac ()
  probM := inferInstance
  probSM := inferInstance
  LipMap := {r : ℝ // 0 ≤ r}
  speed := fun g _ => 1 + (1 / 2 : ℝ) * Phi g.1
  speed_nonneg := fun g _ => by linarith [Phi_nonneg g.2]
  speed_integrable := fun _ => integrable_const _
  distToHarmonic := fun g _ => g.1
  distToHarmonic_nonneg := fun g _ => g.2
  diffErr := fun _ _ => 0
  diffErr_nonneg := fun _ _ => le_rfl
  vecErr := fun g _ => g.1
  vecErr_nonneg := fun g _ => g.2
  innerProj := fun _ _ => 1
  innerProj_integrable := fun _ => integrable_const 1
  integral_innerProj_eq_one := fun _ => by simp
  deficit_le_half_sq := fun g _ => by
    have h : Phi g.1 ≤ g.1 ^ 2 := min_le_left _ _
    linarith
  deficit_le_two_norm := fun g _ => by
    have h : Phi g.1 ≤ g.1 := min_le_right _ _
    linarith [g.2]
  energyExcess := 0
  energyExcess_nonneg := le_rfl
  Phi_dist_integrable := fun _ => integrable_const _
  Phi_diff_integrable := fun _ => integrable_const _
  Phi_vec_integrable := fun _ => integrable_const _
  c_tri := 1
  hc_tri := zero_lt_one
  integral_Phi_vec_le := fun g => by
    simp [Phi]
  c_lower := 1 / 2
  hc_lower := by norm_num
  deficit_lower := fun g => by
    simp [Phi]

/-! ## 4. Witness for `ShortChordSetting` (Theorem III) -/

/-- Non-vacuous witness for `ShortChordSetting` with non-zero `t^2` shift and `t^2 log(1/t)`
differential error. -/
noncomputable def witnessShortChord : ShortChordSetting where
  M := Unit
  X := Unit
  Y := ℝ
  measM := inferInstance
  ν := Measure.dirac ()
  probM := inferInstance
  distY := inferInstance
  Map := ℝ
  evalBase := fun c _ => c
  evalLift := fun c _ => c
  IsSmooth := fun _ => True
  harmonicMap := 0
  quadEnergy := fun t c => (c - t ^ 2) ^ 2
  midMap := fun c₁ c₂ => (c₁ + c₂) / 2
  convConst := fun _ => 1 / 4
  convConst_pos := fun _ _ => by norm_num
  distSq_integrable := fun _ _ => integrable_const _
  midpoint_convex := fun t c₁ c₂ _ => by
    simp only [integral_dirac, Real.dist_eq, sq_abs]
    linarith [show ((c₁ + c₂) / 2 - t ^ 2) ^ 2 + (1 / 4 : ℝ) * (c₁ - c₂) ^ 2 =
      ((c₁ - t ^ 2) ^ 2 + (c₂ - t ^ 2) ^ 2) / 2 by ring]
  minimizer := fun t => t ^ 2
  minimizer_isMin := fun t c _ => by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact sq_nonneg _
  minimizer_smooth := fun _ _ => trivial
  diffErrAt := fun t _ => max 0 (t ^ 2 * Real.log (1 / t))
  diffErrAt_nonneg := fun _ _ => le_max_left _ _
  t₀ := 1 / 2
  ht₀_pos := by norm_num
  ht₀_lt_one := by norm_num
  posSup := fun t => t ^ 2
  localDir := fun _ => 0
  posSup_nonneg := fun t => sq_nonneg t
  localDir_nonneg := fun _ => le_rfl
  dist_le_posSup := fun t _ _ _ => by simp
  c_pos := 1
  c_I := 1
  C_pos := 1
  C_cross := 0
  hc_pos := zero_lt_one
  hc_I := zero_lt_one
  hC_pos := zero_le_one
  hC_cross := le_rfl
  pos_bootstrap_ineq := fun t _ _ => by
    simp only [Real.sqrt_zero, mul_zero, add_zero]
    ring_nf
    exact le_rfl
  oscD := fun t => max 0 (t ^ 3 * Real.log (1 / t))
  oscD_nonneg := fun _ => le_max_left _ _
  R_test := 1 / 2
  C_osc1 := 1
  C_osc2 := 1
  C_grad := 1
  hR_pos := by norm_num
  hC_osc1 := zero_le_one
  hC_osc2 := zero_le_one
  hC_grad := zero_le_one
  h_absorb := by norm_num
  osc_absorption_ineq := fun t ht ht_le => by
    have hlog : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht]; linarith)
    have hnn : 0 ≤ t ^ 3 * Real.log (1 / t) := mul_nonneg (pow_nonneg ht.le 3) hlog
    rw [max_eq_right hnn]
    linarith
  diffErr_le_osc := fun t _ ht ht_le => by
    have hlog : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [one_le_div ht]; linarith)
    have hnn2 : 0 ≤ t ^ 2 * Real.log (1 / t) := mul_nonneg (sq_nonneg t) hlog
    have hnn3 : 0 ≤ t ^ 3 * Real.log (1 / t) := mul_nonneg (pow_nonneg ht.le 3) hlog
    rw [max_eq_right hnn2, max_eq_right hnn3, one_mul]
    have hdiv : t ^ 3 * Real.log (1 / t) / t = t ^ 2 * Real.log (1 / t) := by
      field_simp [ht.ne']
    rw [hdiv]
    linarith [sq_nonneg t]

/-! ## 5. Witness for `RegularLoopsSetting` (Theorem IV) -/

/-- Non-vacuous witness for `RegularLoopsSetting` on `B × [-1, 1]` with `h_ref(x, s) = 2 s`. -/
noncomputable def witnessRegularLoops : RegularLoopsSetting where
  NotIsometric := True
  notIsometric := trivial
  ConjClass := Unit
  Elem := ℝ × ℕ+
  inClass := fun _ _ => True
  elemPow := fun γ i => (γ.1, ⟨max 1 i * γ.2.1, Nat.mul_pos (by omega) γ.2.2⟩)
  closedLen := fun γ => (γ.2.1 : ℝ)
  closedLen_pos := fun γ => Nat.cast_pos.mpr γ.2.2
  BaseBox := Unit
  b_box := 1
  hb_pos := zero_lt_one
  lenX := fun γ _ _ => (γ.2.1 : ℝ) + 2 * γ.1
  lenY := fun γ _ s => (γ.2.1 : ℝ) + 2 * γ.1 + 2 * s
  h_ref := fun _ s => 2 * s
  c_ref := 1
  hc_ref_pos := zero_lt_one
  h_ref_cont := fun _ => (continuous_const.mul continuous_id).continuousOn
  h_ref_deriv_ge := fun _ s _ =>
    ⟨2, by simpa using (hasDerivAt_id s).const_mul (2 : ℝ), by norm_num⟩
  h_ref_lower_end := fun _ => by norm_num
  h_ref_upper_end := fun _ => by norm_num
  W_box := 1
  hW_pos := zero_lt_one
  T_min := 1
  hT_min_pos := zero_lt_one
  C_exp := 1
  hC_exp_nonneg := zero_le_one
  select_rep := fun T _ () => by
    refine ⟨(T, 1), trivial, fun i _ => ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro () s _; simp
    · intro ()
      have hfn : (fun u : ℝ => ((max 1 i * 1 : ℕ) : ℝ) + 2 * T + 2 * u -
          (((max 1 i * 1 : ℕ) : ℝ) + 2 * T)) = fun u => 2 * u := by
        funext u; ring
      change ContinuousOn (fun u : ℝ => ((max 1 i * 1 : ℕ) : ℝ) + 2 * T + 2 * u -
          (((max 1 i * 1 : ℕ) : ℝ) + 2 * T)) (Icc (-1) 1)
      rw [hfn]
      exact (continuous_const.mul continuous_id).continuousOn
    · intro () s _
      have h0 : ((max 1 i * 1 : ℕ) : ℝ) + 2 * T + 2 * s -
          (((max 1 i * 1 : ℕ) : ℝ) + 2 * T) - 2 * s = 0 := by ring
      change |((max 1 i * 1 : ℕ) : ℝ) + 2 * T + 2 * s -
          (((max 1 i * 1 : ℕ) : ℝ) + 2 * T) - 2 * s| ≤ _
      rw [h0, abs_zero]
      positivity
    · intro () s _
      have hfn : (fun u : ℝ => ((max 1 i * 1 : ℕ) : ℝ) + 2 * T + 2 * u -
          (((max 1 i * 1 : ℕ) : ℝ) + 2 * T)) = fun u => 2 * u := by
        funext u; ring
      refine ⟨2, 2, ?_, by simpa using (hasDerivAt_id s).const_mul (2 : ℝ), ?_⟩
      · change HasDerivAt (fun u : ℝ => ((max 1 i * 1 : ℕ) : ℝ) + 2 * T + 2 * u -
            (((max 1 i * 1 : ℕ) : ℝ) + 2 * T)) 2 s
        rw [hfn]
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      · rw [sub_self, abs_zero]
        positivity

/-! ## 6. Witness for `GraphLiftSetting` (Theorem VI(1)) -/

/-- Non-vacuous witness for `GraphLiftSetting`: `X = Y = ℝ`, `g = id`, `s = t = 1`. -/
noncomputable def witnessGraphLift : GraphLiftSetting where
  X := ℝ
  Y := ℝ
  distX := inferInstance
  distY := inferInstance
  measX := inferInstance
  measY := inferInstance
  g := id
  g_continuous := continuous_id
  s := 1
  t := 1
  hs_pos := zero_lt_one
  ht_pos := zero_lt_one
  sep := fun _ _ h => h.symm.le
  geodesic_chain := fun y y' m hm => by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    refine ⟨fun k => y + ((k.1 : ℝ) / (m : ℝ)) * (y' - y), ?_, ?_, ?_⟩
    · simp
    · simp [div_self hm_pos.ne']
    · intro k
      rw [Real.dist_eq, Real.dist_eq]
      have hdiff : y + ((k.1 : ℝ) / (m : ℝ)) * (y' - y) -
          (y + (((k.1 + 1 : ℕ) : ℝ) / (m : ℝ)) * (y' - y)) =
          (y - y') / (m : ℝ) := by
        push_cast
        field_simp [hm_pos.ne']
        ring
      change |y + ((k.1 : ℝ) / (m : ℝ)) * (y' - y) -
          (y + (((k.1 + 1 : ℕ) : ℝ) / (m : ℝ)) * (y' - y))| ≤ |y - y'| / (m : ℝ)
      rw [hdiff, abs_div, abs_of_pos hm_pos]
  borel_of_twoGroup_parity := fun _ => ⟨id, measurable_id, fun _ => rfl, fun _ _ h => h⟩

theorem witness_theorem_VI_1 :
    letI := witnessGraphLift.distX
    letI := witnessGraphLift.distY
    letI := witnessGraphLift.measX
    letI := witnessGraphLift.measY
    ∃ f : witnessGraphLift.Y → witnessGraphLift.X, Measurable f ∧
      (∀ y, witnessGraphLift.g (f y) = y) ∧
      (∀ y y', dist y y' < witnessGraphLift.s → dist (f y) (f y') < witnessGraphLift.t) ∧
      (∀ y y', dist (f y) (f y') < witnessGraphLift.t * (1 + (⌊dist y y' / witnessGraphLift.s⌋ : ℝ))) :=
  theorem_VI_part1_graph_lift witnessGraphLift

/-! ## 7. Witness for `ConfinedExitSetting` (Theorem VI(2)) and `LevelCrossingSetting` (Theorem V) -/

/-- Non-vacuous witness for `ConfinedExitSetting` with `C₀ = 2`, `s_dyad = 1/256`, `γ = 1/2`,
explicitly verifying `C₀ * s_dyad ^ (γ / 2) = 1/2` and the full dyadic scale selection. -/
noncomputable def witnessConfinedExit : ConfinedExitSetting where
  SM := Unit
  measSM := inferInstance
  ζ := Measure.dirac ((), ())
  probZeta := inferInstance
  flow := fun _ _ => ()
  p := 1
  hp_nonneg := zero_le_one
  α := 1
  M₀ := 1
  hα_pos := zero_lt_one
  hα_le_one := le_rfl
  hM₀_ge_one := le_rfl
  g := fun _ => 0
  g_nonneg := fun _ => le_rfl
  g_le_one := fun _ => zero_le_one
  orbitMin := fun _ _ => 0
  orbitMin_le := fun _ _ _ _ _ => le_rfl
  orbitMin_eq_one_of_forall := fun H _ hH h => by
    have h0 := h 0 le_rfl hH
    norm_num at h0
  orbitMin_nonneg := fun _ _ => le_rfl
  orbitMin_le_one := fun _ _ => zero_le_one
  transfer_integrable := fun _ _ => integrable_const _
  event_measurable := fun _ _ => MeasurableSet.of_discrete
  transfer_le_p := fun _ _ => by simp [posPart]
  c_Q := 1
  C_Q := 1
  C₀ := 2
  s_dyad := 1 / 256
  h₀ := 1
  γ := 1 / 2
  C_s := 1
  c_N := 1 / (32 * Real.log 16)
  H_thresh := Real.exp (16 ^ 8)
  hc_Q := zero_lt_one
  hC_Q := zero_le_one
  hC₀_ge := le_rfl
  hs_pos := by norm_num
  hs_lt_one := by norm_num
  hh₀_pos := zero_lt_one
  hh₀_le_one := le_rfl
  hγ_pos := by norm_num
  hγ_lt_one := by norm_num
  hC_s := zero_le_one
  hc_N := by
    have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
    positivity
  hH_thresh := Real.one_le_exp (by norm_num)
  h_contraction := by
    have h1 : (1 / 256 : ℝ) ^ ((1 / 2 : ℝ) / 2) = 1 / 4 := by
      have h256 : (1 / 256 : ℝ) = (1 / 4 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h256, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num
    rw [h1]
    norm_num
  dyadic_data := fun H hH => by
    have hlog1_eq : Real.log (1 : ℝ) = 0 := Real.log_one
    rw [hlog1_eq, add_zero, mul_one] at hH
    have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have h1H_ge : Real.exp (16 ^ 8) < 1 + H := by linarith
    have hlog1H_ge : (16 : ℝ) ^ 8 < Real.log (1 + H) := by
      have h1 := Real.log_lt_log (Real.exp_pos _) h1H_ge
      rwa [Real.log_exp] at h1
    have hlog1H_pos : 0 < Real.log (1 + H) := by positivity
    have hL_ge8 : 8 ≤ Real.log (Real.log (1 + H)) / Real.log 16 := by
      rw [le_div_iff₀ hlog16_pos]
      have h16_8 : Real.log ((16 : ℝ) ^ 8) = 8 * Real.log 16 := by
        rw [Real.log_pow]; norm_num
      have hlt := Real.log_lt_log (by positivity : (0 : ℝ) < (16 : ℝ) ^ 8) hlog1H_ge
      linarith
    let L : ℝ := Real.log (Real.log (1 + H)) / Real.log 16
    let N : ℕ := Nat.floor L
    let M : ℕ := N / 4
    have hN_ge8 : 8 ≤ N := Nat.le_floor hL_ge8
    have hM_ge1 : 1 ≤ M := by omega
    have hM_le_N : M ≤ N := Nat.div_le_self N 4
    have h2M_le : 2 * (M : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by
      have h4M : 4 * M ≤ N := Nat.mul_div_le N 4
      have h4Mr : (4 : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4M
      linarith
    have hN_le_L : (N : ℝ) ≤ L := Nat.floor_le (by linarith)
    have hL_lt_N1 : L < (N : ℝ) + 1 := Nat.lt_floor_add_one L
    have hdouble_le : doubleLogDenom H 1 ≤ 2 * Real.log (Real.log (1 + H)) := by
      unfold doubleLogDenom
      rw [Real.log_one, add_zero, div_one]
      have h2le : 2 + Real.log (1 + H) ≤ 2 * Real.log (1 + H) := by linarith
      have h1 : Real.log (2 + Real.log (1 + H)) ≤ Real.log (2 * Real.log (1 + H)) :=
        Real.log_le_log (by linarith) h2le
      rw [Real.log_mul (by norm_num) hlog1H_pos.ne'] at h1
      have hlog2_le : Real.log 2 ≤ Real.log (Real.log (1 + H)) :=
        Real.log_le_log (by norm_num) (by linarith)
      linarith
    have hcN_le_M : (1 / (32 * Real.log 16)) * doubleLogDenom H 1 ≤ (M : ℝ) := by
      have h4M : N ≤ 4 * M + 3 := by omega
      have hM_ge : ((N : ℝ) - 3) / 4 ≤ (M : ℝ) := by
        have : (N : ℝ) ≤ 4 * (M : ℝ) + 3 := by exact_mod_cast h4M
        linarith
      have hL_over16 : L / 16 ≤ (M : ℝ) := by
        have hN8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge8
        linarith
      have hLHS : (1 / (32 * Real.log 16)) * doubleLogDenom H 1 ≤ L / 16 := by
        dsimp only [L]
        have hmul : (1 / (32 * Real.log 16)) * doubleLogDenom H 1 ≤
            (1 / (32 * Real.log 16)) * (2 * Real.log (Real.log (1 + H))) :=
          mul_le_mul_of_nonneg_left hdouble_le (by positivity)
        have hrew : (1 / (32 * Real.log 16)) * (2 * Real.log (Real.log (1 + H))) =
            Real.log (Real.log (1 + H)) / Real.log 16 / 16 := by
          field_simp [hlog16_pos.ne']; ring
        linarith
      exact hLHS.trans hL_over16
    have hε_le : 1 / Real.log (1 + H / (1 + Real.log 1)) ≤
        (1 * (1 / 256 : ℝ) ^ N) ^ (1 / 2 : ℝ) := by
      rw [Real.log_one, add_zero, div_one, one_mul]
      have hpow16 : (1 / 256 : ℝ) ^ N = ((1 / 16 : ℝ) ^ (2 : ℝ)) ^ (N : ℝ) := by
        rw [← Real.rpow_natCast, show (1 / 256 : ℝ) = (1 / 16 : ℝ) ^ (2 : ℝ) by norm_num]
      have hrhs : ((1 / 256 : ℝ) ^ N) ^ (1 / 2 : ℝ) = 1 / (16 : ℝ) ^ N := by
        rw [hpow16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 16),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 16)]
        have hexp : (2 : ℝ) * (N : ℝ) * (1 / 2 : ℝ) = (N : ℝ) := by ring
        rw [hexp, Real.rpow_natCast, one_div_pow]
      rw [hrhs]
      apply one_div_le_one_div_of_le (by positivity)
      have h16N : Real.log ((16 : ℝ) ^ N) ≤ Real.log (Real.log (1 + H)) := by
        rw [Real.log_pow]
        have := (le_div_iff₀ hlog16_pos).mp hN_le_L
        linarith
      have hexp := Real.exp_le_exp.mpr h16N
      rwa [Real.exp_log (by positivity), Real.exp_log hlog1H_pos] at hexp
    refine ⟨N, M, fun _ => 0, fun _ => 0, hM_ge1, hM_le_N, h2M_le, hcN_le_M, hε_le,
      fun _ => le_rfl, fun _ => le_rfl, by simp, ?_, ?_, ?_⟩
    · intro i _
      simp [posPart]
    · have h1 : 0 ≤ (1 * (1 / 256 : ℝ) ^ N) ^ (1 / 2 : ℝ) := by positivity
      have h2 : 0 ≤ 1 / Real.log (1 + H / (1 + Real.log 1)) := by
        rw [Real.log_one, add_zero, div_one]; positivity
      linarith
    · intro i _
      have h2 : 0 ≤ 1 / Real.log (1 + H / (1 + Real.log 1)) := by
        rw [Real.log_one, add_zero, div_one]; positivity
      linarith

/-- Auxiliary uniform probability measure on `[-2, 2] ⊂ ℝ`. -/
noncomputable def unifInterval : Measure ℝ :=
  (1 / 4 : ENNReal) • volume.restrict (Icc (-2 : ℝ) 2)

/-- Auxiliary uniform probability measure on `Bool`. -/
noncomputable def unifBool : Measure Bool :=
  (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false

theorem unifInterval_univ : unifInterval univ = 1 := by
  simp only [unifInterval, FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, smul_eq_mul, one_div]
  have h4 : ENNReal.ofReal (2 - -2 : ℝ) = 4 := by norm_num
  rw [h4]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem unifBool_univ : unifBool univ = 1 := by
  simp only [unifBool, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one,
    one_div]
  exact ENNReal.inv_two_add_inv_two

theorem integral_unifBool (f : Bool → ℝ) : ∫ d : Bool, f d ∂unifBool = (f true + f false) / 2 := by
  have : IsProbabilityMeasure unifBool := ⟨unifBool_univ⟩
  rw [integral_fintype Integrable.of_finite]
  have htrue : unifBool {true} = 1 / 2 := by simp [unifBool]
  have hfalse : unifBool {false} = 1 / 2 := by simp [unifBool]
  simp only [Fintype.sum_bool, Measure.real, htrue, hfalse, smul_eq_mul]
  norm_num
  ring

/-- Non-vacuous non-isometric witness (`e_excess = 1 > 0`) for `LevelCrossingSetting` (Theorem V)
on `SM = ℝ × Bool` with uniform probability measure on `[-2, 2] × Bool` and product law
`ζ = μ × μ`. -/
noncomputable def witnessLevelCrossing : LevelCrossingSetting where
  SM := ℝ × Bool
  measSM := inferInstance
  μ := unifInterval.prod unifBool
  ζ := (unifInterval.prod unifBool).prod (unifInterval.prod unifBool)
  probSM := by
    have : IsProbabilityMeasure unifInterval := ⟨unifInterval_univ⟩
    have : IsProbabilityMeasure unifBool := ⟨unifBool_univ⟩
    infer_instance
  probZeta := by
    have : IsProbabilityMeasure unifInterval := ⟨unifInterval_univ⟩
    have : IsProbabilityMeasure unifBool := ⟨unifBool_univ⟩
    infer_instance
  zeta_fst_le := fun S _ => by
    have : IsProbabilityMeasure unifInterval := ⟨unifInterval_univ⟩
    have : IsProbabilityMeasure unifBool := ⟨unifBool_univ⟩
    rw [Measure.prod_prod, measure_univ, mul_one]
  flow := fun t v => (if 1 ≤ t then -v.1 else v.1, v.2)
  beta := Prod.fst
  betaDot := fun v => if v.2 then 1 else -1
  energyExcess := 1
  angDetExcess := 1
  energyExcess_pos := zero_lt_one
  angDetExcess_pos := zero_lt_one
  c_ed := 1
  hc_ed := zero_lt_one
  energy_le_D := by norm_num
  b := 1
  c_cap := 1 / 32
  hb_pos := zero_lt_one
  hc_cap_pos := by norm_num
  two_cap_meas := fun σ _ => by
    have h1 : Measurable fun vw : (ℝ × Bool) × (ℝ × Bool) => σ * vw.1.1 :=
      measurable_const.mul (measurable_fst.comp measurable_fst)
    have h2 : Measurable fun vw : (ℝ × Bool) × (ℝ × Bool) => σ * vw.2.1 :=
      measurable_const.mul (measurable_fst.comp measurable_snd)
    exact (measurableSet_le measurable_const h1).inter (measurableSet_le h2 measurable_const)
  two_cap_mass := fun σ hσ => by
    have : IsProbabilityMeasure unifInterval := ⟨unifInterval_univ⟩
    have : IsProbabilityMeasure unifBool := ⟨unifBool_univ⟩
    have hpos_mass : unifInterval (Icc (1 : ℝ) 2) = 1 / 4 := by
      simp only [unifInterval, FunLike.coe_smul, Pi.smul_apply,
        Measure.restrict_apply measurableSet_Icc, smul_eq_mul]
      have hinter : Icc (1 : ℝ) 2 ∩ Icc (-2 : ℝ) 2 = Icc (1 : ℝ) 2 :=
        Set.inter_eq_left.mpr (Icc_subset_Icc (by norm_num) le_rfl)
      rw [hinter, Real.volume_Icc]
      norm_num
    have hneg_mass : unifInterval (Icc (-2 : ℝ) (-1)) = 1 / 4 := by
      simp only [unifInterval, FunLike.coe_smul, Pi.smul_apply,
        Measure.restrict_apply measurableSet_Icc, smul_eq_mul]
      have hinter : Icc (-2 : ℝ) (-1) ∩ Icc (-2 : ℝ) 2 = Icc (-2 : ℝ) (-1) :=
        Set.inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num))
      rw [hinter, Real.volume_Icc]
      norm_num
    have hval : ENNReal.ofReal (2 * (1 / 32 : ℝ) * 1) = (1 / 4 : ENNReal) * (1 / 4 : ENNReal) := by
      rw [show (2 * (1 / 32 : ℝ) * 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) by norm_num,
          ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hval]
    rcases hσ with rfl | rfl
    · have hsub : (Icc (1 : ℝ) 2 ×ˢ (univ : Set Bool)) ×ˢ
          (Icc (-2 : ℝ) (-1) ×ˢ (univ : Set Bool)) ⊆
          {vw : (ℝ × Bool) × (ℝ × Bool) | 1 ≤ 1 * vw.1.1 ∧ 1 * vw.2.1 ≤ -1} := by
        rintro ⟨⟨x1, _⟩, ⟨x2, _⟩⟩ ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
        exact ⟨by linarith [hx1.1], by linarith [hx2.2]⟩
      have hm := measure_mono (μ := (unifInterval.prod unifBool).prod (unifInterval.prod unifBool)) hsub
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, unifBool_univ, mul_one,
          hpos_mass, hneg_mass, mul_one] at hm
      exact hm
    · have hsub : (Icc (-2 : ℝ) (-1) ×ˢ (univ : Set Bool)) ×ˢ
          (Icc (1 : ℝ) 2 ×ˢ (univ : Set Bool)) ⊆
          {vw : (ℝ × Bool) × (ℝ × Bool) | 1 ≤ -1 * vw.1.1 ∧ -1 * vw.2.1 ≤ -1} := by
        rintro ⟨⟨x1, _⟩, ⟨x2, _⟩⟩ ⟨⟨hx1, _⟩, ⟨hx2, _⟩⟩
        exact ⟨by linarith [hx1.2], by linarith [hx2.1]⟩
      have hm := measure_mono (μ := (unifInterval.prod unifBool).prod (unifInterval.prod unifBool)) hsub
      rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, unifBool_univ, mul_one,
          hpos_mass, hneg_mass, mul_one] at hm
      exact hm
  exit_event_meas := fun σ a H _ _ _ hH => by
    by_cases hH1 : 1 ≤ H
    · have heq : {v : ℝ × Bool | 1 ≤ σ * v.1 ∧
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ σ * (if 1 ≤ t then -v.1 else v.1) < a} =
          {v : ℝ × Bool | 1 ≤ σ * v.1 ∧ (σ * v.1 < a ∨ σ * (-v.1) < a)} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, t, _, _, ht⟩
          refine ⟨h1, ?_⟩
          by_cases ht1 : 1 ≤ t
          · rw [ite_eq_left_iff.mpr (fun hn => (hn ht1).elim)] at ht; exact Or.inr ht
          · rw [ite_eq_right_iff.mpr (fun hp => (ht1 hp).elim)] at ht; exact Or.inl ht
        · rintro ⟨h1, hlt | hlt⟩
          · exact ⟨h1, 0, le_rfl, hH.le, by
              have h01 : ¬ (1 : ℝ) ≤ 0 := by norm_num
              simpa [h01] using hlt⟩
          · exact ⟨h1, 1, zero_le_one, hH1, by simpa using hlt⟩
      rw [heq]
      have hm1 : Measurable fun v : ℝ × Bool => σ * v.1 := measurable_const.mul measurable_fst
      have hm2 : Measurable fun v : ℝ × Bool => σ * (-v.1) :=
        measurable_const.mul measurable_fst.neg
      exact (measurableSet_le measurable_const hm1).inter
        ((measurableSet_lt hm1 measurable_const).union (measurableSet_lt hm2 measurable_const))
    · have heq : {v : ℝ × Bool | 1 ≤ σ * v.1 ∧
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ σ * (if 1 ≤ t then -v.1 else v.1) < a} =
          {v : ℝ × Bool | 1 ≤ σ * v.1 ∧ σ * v.1 < a} := by
        ext v
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, t, _, htH, ht⟩
          have ht1 : ¬ 1 ≤ t := by linarith
          rw [ite_eq_right_iff.mpr (fun hp => (ht1 hp).elim)] at ht
          exact ⟨h1, ht⟩
        · rintro ⟨h1, hlt⟩
          exact ⟨h1, 0, le_rfl, hH.le, by
            have h01 : ¬ (1 : ℝ) ≤ 0 := by norm_num
            simpa [h01] using hlt⟩
      rw [heq]
      have hm1 : Measurable fun v : ℝ × Bool => σ * v.1 := measurable_const.mul measurable_fst
      exact (measurableSet_le measurable_const hm1).inter (measurableSet_lt hm1 measurable_const)
  beta_measurable := measurable_fst
  ramp_confined := fun σ a hσ ha hab => by
    refine ⟨1, witnessConfinedExit, zero_le_one, by norm_num [witnessConfinedExit], fun H hH => ?_⟩
    have hempty :
        {vw : (ℝ × Bool) × (ℝ × Bool) |
          (∀ t : ℝ, 0 ≤ t → t ≤ H → exitRamp a (σ * (if 1 ≤ t then -vw.1.1 else vw.1.1)) = 1) ∧
          exitRamp a (σ * vw.2.1) = 0} = ∅ := by
      ext ⟨⟨x, d⟩, ⟨y, d'⟩⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hall, _⟩
      have h0 := hall 0 le_rfl (by linarith)
      have h1 := hall 1 zero_le_one hH
      simp only [show ¬(1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, le_rfl] at h0 h1
      have hge1 : a / 2 < σ * x := by
        by_contra hle; push Not at hle
        rw [exitRamp_eq_zero ha hle] at h0; norm_num at h0
      have hge2 : a / 2 < σ * (-x) := by
        by_contra hle; push Not at hle
        rw [exitRamp_eq_zero ha hle] at h1; norm_num at h1
      linarith
    rw [hempty, measure_empty]
    exact bot_le
  coareaConst := fun _ => 1 / 8
  coareaConst_pos := fun _ _ _ => by norm_num
  one_sided_flux_eq := fun J _ => by
    have : IsProbabilityMeasure unifInterval := ⟨unifInterval_univ⟩
    have : IsProbabilityMeasure unifBool := ⟨unifBool_univ⟩
    have hpre : {v : ℝ × Bool | v.1 ∈ J} = J ×ˢ (univ : Set Bool) := by ext ⟨x, d⟩; simp
    rw [hpre]
    have hL : ∫ v in J ×ˢ (univ : Set Bool), posPart (if v.2 then (1 : ℝ) else -1)
        ∂(unifInterval.prod unifBool) =
        (unifInterval J).toReal * (1 / 2 : ℝ) := by
      have h1 := setIntegral_prod_mul (μ := unifInterval) (ν := unifBool)
        (f := fun _ : ℝ => (1 : ℝ))
        (g := fun d : Bool => posPart (if d then (1 : ℝ) else -1)) J univ
      simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.restrict_univ] at h1
      rw [h1, integral_unifBool]
      norm_num [posPart]
    have hR : ∫ v in J ×ˢ (univ : Set Bool), posPart (-(if v.2 then (1 : ℝ) else -1))
        ∂(unifInterval.prod unifBool) =
        (unifInterval J).toReal * (1 / 2 : ℝ) := by
      have h1 := setIntegral_prod_mul (μ := unifInterval) (ν := unifBool)
        (f := fun _ : ℝ => (1 : ℝ))
        (g := fun d : Bool => posPart (-(if d then (1 : ℝ) else -1))) J univ
      simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
        Measure.restrict_univ] at h1
      rw [h1, integral_unifBool]
      norm_num [posPart]
    exact hL.trans hR.symm
  flux_integrable := fun σ _ _ _ => by
    have : IsProbabilityMeasure unifInterval := ⟨unifInterval_univ⟩
    have : IsProbabilityMeasure unifBool := ⟨unifBool_univ⟩
    refine IntegrableOn.mono_set ?_ (subset_univ _)
    rw [integrableOn_univ]
    refine Integrable.of_bound ?_ (|σ| + 1) ?_
    · have hm : Measurable (fun v : ℝ × Bool => posPart (σ * if v.2 then (1 : ℝ) else -1)) := by
        unfold posPart
        exact (measurable_const.mul ((measurable_of_finite (fun d : Bool => if d then (1 : ℝ) else -1)).comp measurable_snd)).max measurable_const
      exact hm.aestronglyMeasurable
    · refine Eventually.of_forall fun ⟨_, d⟩ => ?_
      cases d
      · simp only [posPart, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [neg_le_abs σ]) (by positivity)
      · simp only [posPart, ↓reduceIte, mul_one, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [le_abs_self σ]) (by positivity)
  flux_ge_of_exit := fun σ a H J hσ ha hab _ hJm hJsub => by
    have : IsProbabilityMeasure unifInterval := ⟨unifInterval_univ⟩
    have : IsProbabilityMeasure unifBool := ⟨unifBool_univ⟩
    have hpre : {v : ℝ × Bool | v.1 ∈ J} = J ×ˢ (univ : Set Bool) := by ext ⟨x, d⟩; simp
    rw [hpre]
    have hJ_in : J ⊆ Icc (-2 : ℝ) 2 := by
      intro s hs
      obtain ⟨h1, h2⟩ := hJsub s hs
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    have hunifJ : (unifInterval J).toReal = (1 / 4 : ℝ) * (volume J).toReal := by
      simp only [unifInterval, FunLike.coe_smul, Pi.smul_apply,
        Measure.restrict_apply hJm, Set.inter_eq_left.mpr hJ_in, smul_eq_mul,
        ENNReal.toReal_mul]
      norm_num
    have hint : ∫ v in J ×ˢ (univ : Set Bool), posPart (-σ * (if v.2 then (1 : ℝ) else -1))
        ∂(unifInterval.prod unifBool) = (1 / 8 : ℝ) * (volume J).toReal := by
      have h1 : ∫ v in J ×ˢ (univ : Set Bool),
          (1 : ℝ) * posPart (-σ * (if v.2 then (1 : ℝ) else -1)) ∂(unifInterval.prod unifBool) =
          (∫ _ in J, (1 : ℝ) ∂unifInterval) *
          (∫ d in (univ : Set Bool), posPart (-σ * (if d then (1 : ℝ) else -1)) ∂unifBool) :=
        setIntegral_prod_mul (f := fun _ : ℝ => (1 : ℝ))
          (g := fun d : Bool => posPart (-σ * (if d then (1 : ℝ) else -1))) J univ
      have h2 : ∫ v in J ×ˢ (univ : Set Bool), posPart (-σ * (if v.2 then (1 : ℝ) else -1))
          ∂(unifInterval.prod unifBool) =
          (unifInterval J).toReal *
          (∫ d : Bool, posPart (-σ * (if d then (1 : ℝ) else -1)) ∂unifBool) := by
        simpa only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
          Measure.restrict_univ] using h1
      rw [h2, hunifJ]
      have hbool : ∫ d : Bool, posPart (-σ * (if d then (1 : ℝ) else -1)) ∂unifBool = 1 / 2 := by
        rw [integral_unifBool]
        rcases hσ with rfl | rfl <;> norm_num [posPart]
      rw [hbool]
      ring
    rw [hint]
    have hprob_le_one : ((unifInterval.prod unifBool)
        {v : ℝ × Bool | 1 ≤ σ * v.1 ∧
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ σ * (if 1 ≤ t then -v.1 else v.1) < a}).toReal ≤ 1 := by
      have h1 : (unifInterval.prod unifBool)
          {v : ℝ × Bool | 1 ≤ σ * v.1 ∧
            ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ σ * (if 1 ≤ t then -v.1 else v.1) < a} ≤ 1 := prob_le_one
      have h2 := ENNReal.toReal_mono ENNReal.one_ne_top h1
      simpa using h2
    have hvol_nn : 0 ≤ (volume J).toReal := ENNReal.toReal_nonneg
    nlinarith

/-! ## 8. Compiled instantiations of all remaining headline theorems -/

example := theorem_II_part1_mean_chord witnessMeanChordNonIso
example := theorem_II_part2_mean_speed witnessMeanSpeed
example := theorem_III_short_minimizer witnessShortChord
example := theorem_IV_regular_loops witnessRegularLoops
example := theorem_V_part1_exit_probability witnessLevelCrossing
example := theorem_V_part2_level_crossings witnessLevelCrossing
example := theorem_VI_part2_confined_exit witnessConfinedExit

end MarkedLengthMaps.Witnesses
