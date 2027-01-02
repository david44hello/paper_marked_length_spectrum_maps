-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedLengthMaps.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Theorem II (`main:mean` parts (1) and (2): `fixedchord` and `endpointderivative`)

Proves:
1. `mean_chord_eq_integral_Eplus` and `mean_chord_eq_half_sum`: flow-invariance and reversal
   involution identities expressing `∫ d_t(g) dμ - t = ∫ E_+ dμ = (1/2) ∫ (E_+ + E_-) dμ`.
2. `theorem_II_part1_mean_chord`: Theorem II(1) (`main:mean`(1)), including both sides of
   `inf_g ∫ d_t(g) dμ - t ≍ min(t, 1) * e_excess`, attainment, and the exact characterization
   of isometric markings.
3. Full `Phi(s) = min(s^2, s)` calculus (`Phi_nonneg`, `Phi_mono`, `Phi_doubling`, `Phi_add_le`,
   `deficit_le_two_Phi`).
4. `theorem_II_part2_mean_speed`: Theorem II(2) (`main:mean`(2)), two-sided control of
   `∫ |dg(v)| dμ - 1` by `e_excess + ∫ (Phi r + Phi |dg - P dF|) dν`.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MarkedLengthMaps

/-! ## Part 1: Chord-Busemann identities and Theorem II(1) (`fixedchord`) -/

/-- For any measure-preserving map `T` and integrable function `f`,
`∫ (f (T x) - f x) dμ = 0`. -/
theorem integral_comp_sub_self_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ) :
    ∫ x, (f (T x) - f x) ∂μ = 0 := by
  have hfT : Integrable (fun x => f (T x)) μ := by
    have hfm : Integrable f (Measure.map T μ) := by rwa [hT.map_eq]
    exact (integrable_map_measure hfm.aestronglyMeasurable hT.measurable.aemeasurable).mp hfm
  have hmap : ∫ y, f y ∂(Measure.map T μ) = ∫ x, f (T x) ∂μ :=
    integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hf.aestronglyMeasurable)
  rw [integral_sub hfT hf, ← hmap, hT.map_eq, sub_self]

/-- Mean chord excess equals the integral of the forward Busemann-chord error `E_+`:
`(∫ d_t(g) dμ) - t = ∫ E_+(t, g) dμ`. -/
theorem mean_chord_eq_integral_Eplus (S : MeanChordSetting) {t : ℝ} (ht : 0 < t) (g : S.Map) :
    letI := S.measSM
    (∫ v, S.chordDist t g v ∂S.μ) - t = ∫ v, S.errPlus t g v ∂S.μ := by
  let _ := S.measSM
  let _ := S.probSM
  have hd_int := S.chordDist_integrable t g ht
  have hb_int := S.busemann_integrable g
  have hb_flow_int : Integrable (fun v => S.busemann g (S.flow t v)) S.μ := by
    have hT := S.flow_mp t
    have hfm : Integrable (S.busemann g) (Measure.map (S.flow t) S.μ) := by rwa [hT.map_eq]
    exact (integrable_map_measure hfm.aestronglyMeasurable hT.measurable.aemeasurable).mp hfm
  have h_eq : (fun v => S.errPlus t g v) =
      fun v => (S.chordDist t g v - t) + (S.busemann g (S.flow t v) - S.busemann g v) := by
    funext v
    rw [S.errPlus_def t g v]
    ring
  have h_int_add :
      ∫ v, ((S.chordDist t g v - t) + (S.busemann g (S.flow t v) - S.busemann g v)) ∂S.μ =
        (∫ v, (S.chordDist t g v - t) ∂S.μ) +
        (∫ v, (S.busemann g (S.flow t v) - S.busemann g v) ∂S.μ) :=
    integral_add (hd_int.sub (integrable_const t)) (hb_flow_int.sub hb_int)
  rw [h_eq, h_int_add]
  have hzero : ∫ v, (S.busemann g (S.flow t v) - S.busemann g v) ∂S.μ = 0 :=
    integral_comp_sub_self_eq_zero (S.flow_mp t) hb_int
  rw [hzero, add_zero, integral_sub hd_int (integrable_const t), integral_const]
  simp

/-- Reversal invariance (`v ↦ -φ_t v`): `∫ E_- dμ = ∫ E_+ dμ`, hence
`(∫ d_t(g) dμ) - t = (1/2) * ∫ (E_+ + E_-) dμ`. -/
theorem mean_chord_eq_half_sum (S : MeanChordSetting) {t : ℝ} (ht : 0 < t) (g : S.Map) :
    letI := S.measSM
    (∫ v, S.chordDist t g v ∂S.μ) - t =
      (1 / 2 : ℝ) * ∫ v, (S.errPlus t g v + S.errMinus t g v) ∂S.μ := by
  let _ := S.measSM
  let _ := S.probSM
  have hd_int := S.chordDist_integrable t g ht
  have hb_int := S.busemann_integrable g
  have hb_flow_int : Integrable (fun v => S.busemann g (S.flow t v)) S.μ := by
    have hT := S.flow_mp t
    have hfm : Integrable (S.busemann g) (Measure.map (S.flow t) S.μ) := by rwa [hT.map_eq]
    exact (integrable_map_measure hfm.aestronglyMeasurable hT.measurable.aemeasurable).mp hfm
  have hep_int : Integrable (S.errPlus t g) S.μ := by
    have h_eq : S.errPlus t g =
        fun v => S.chordDist t g v + S.busemann g (S.flow t v) - S.busemann g v - t := by
      funext v; exact S.errPlus_def t g v
    rw [h_eq]
    exact ((hd_int.add hb_flow_int).sub hb_int).sub (integrable_const t)
  have hem_int : Integrable (S.errMinus t g) S.μ := by
    have h_eq : S.errMinus t g = fun v => S.errPlus t g (S.revFlow t v) := by
      funext v; exact S.errMinus_eq_rev t g v
    rw [h_eq]
    have hT := S.revFlow_mp t
    have hfm : Integrable (S.errPlus t g) (Measure.map (S.revFlow t) S.μ) := by rwa [hT.map_eq]
    exact (integrable_map_measure hfm.aestronglyMeasurable hT.measurable.aemeasurable).mp hfm
  have hrev_eq : ∫ v, S.errMinus t g v ∂S.μ = ∫ v, S.errPlus t g v ∂S.μ := by
    have h_eq : S.errMinus t g = fun v => S.errPlus t g (S.revFlow t v) := by
      funext v; exact S.errMinus_eq_rev t g v
    rw [h_eq]
    have hT := S.revFlow_mp t
    have hmap : ∫ y, S.errPlus t g y ∂(Measure.map (S.revFlow t) S.μ) =
        ∫ v, S.errPlus t g (S.revFlow t v) ∂S.μ :=
      integral_map hT.measurable.aemeasurable
        (by rw [hT.map_eq]; exact hep_int.aestronglyMeasurable)
    rw [← hmap, hT.map_eq]
  rw [integral_add hep_int hem_int, hrev_eq, ← mean_chord_eq_integral_Eplus S ht g]
  ring

/-- **Theorem II(1) (`main:mean`(1) / Theorems `fixedchord` and `chordexistence`)**:
There exist constants `c_lo, c_hi > 0` depending only on the geometric constants of
`MeanChordSetting` (independent of `t`) such that for every `t > 0`, the infimum
`inf_g ∫_{SM} d_Y(g x, g x_t) dμ` is attained by a minimizer `g₀`, satisfies
`c_lo * min t 1 * e_excess ≤ (inf_g ∫ d_t dμ) - t ≤ c_hi * min t 1 * e_excess`,
and the marking is isometric iff the infimum equals `t` for some `t > 0` iff it equals `t`
for every `t > 0`. -/
theorem theorem_II_part1_mean_chord (S : MeanChordSetting) :
    letI := S.measSM
    let meanChord := fun (t : ℝ) (g : S.Map) => ∫ v, S.chordDist t g v ∂S.μ
    let infChord := fun t : ℝ => sInf {y : ℝ | ∃ g : S.Map, y = meanChord t g}
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      (∀ t : ℝ, 0 < t →
        (∃ g₀ : S.Map, meanChord t g₀ = infChord t ∧ ∀ g : S.Map, meanChord t g₀ ≤ meanChord t g) ∧
        c_lo * min t 1 * S.energyExcess ≤ infChord t - t ∧
        infChord t - t ≤ c_hi * min t 1 * S.energyExcess) ∧
      (S.IsIsometric ↔ ∃ t : ℝ, 0 < t ∧ infChord t = t) ∧
      (S.IsIsometric ↔ ∀ t : ℝ, 0 < t → infChord t = t) := by
  let _ := S.measSM
  let _ := S.probSM
  let meanChord := fun (t : ℝ) (g : S.Map) => ∫ v, S.chordDist t g v ∂S.μ
  let infChord := fun t : ℝ => sInf {y : ℝ | ∃ g : S.Map, y = meanChord t g}
  let c_lo : ℝ := S.c_hinge / (2 * S.c_ed_hi)
  let c_hi : ℝ := S.c_upper / S.c_ed_lo
  have hc_lo_pos : 0 < c_lo := div_pos S.hc_hinge (by linarith [S.hc_ed_hi])
  have hc_hi_pos : 0 < c_hi := div_pos S.hc_upper S.hc_ed_lo
  have hmain : ∀ t : ℝ, 0 < t →
      (∃ g₀ : S.Map, meanChord t g₀ = infChord t ∧ ∀ g : S.Map, meanChord t g₀ ≤ meanChord t g) ∧
      c_lo * min t 1 * S.energyExcess ≤ infChord t - t ∧
      infChord t - t ≤ c_hi * min t 1 * S.energyExcess := by
    intro t ht
    obtain ⟨g₀, hg₀⟩ := S.minimizer_exists t ht
    have hleast : IsLeast {y : ℝ | ∃ g : S.Map, y = meanChord t g} (meanChord t g₀) := by
      refine ⟨⟨g₀, rfl⟩, ?_⟩
      rintro y ⟨g, rfl⟩
      exact hg₀ g
    have hinf_eq : infChord t = meanChord t g₀ := hleast.csInf_eq
    have hmin_pos : 0 < min t 1 := lt_min ht zero_lt_one
    -- Lower bound: c_lo * min t 1 * energyExcess ≤ meanChord t g₀ - t.
    have hlower : c_lo * min t 1 * S.energyExcess ≤ infChord t - t := by
      rw [hinf_eq]
      have hhalf := mean_chord_eq_half_sum S ht g₀
      have hsym := S.sym_error_lower t g₀ ht
      have h1 : (S.c_hinge / 2) * min t 1 * S.angDetExcess ≤ meanChord t g₀ - t := by
        dsimp only [meanChord]
        linarith
      have hD : S.energyExcess / S.c_ed_hi ≤ S.angDetExcess :=
        (div_le_iff₀ S.hc_ed_hi).mpr (by linarith [S.energy_le_D])
      have h2 : c_lo * min t 1 * S.energyExcess ≤ (S.c_hinge / 2) * min t 1 * S.angDetExcess := by
        have hnn : 0 ≤ (S.c_hinge / 2) * min t 1 := mul_nonneg (by linarith [S.hc_hinge]) hmin_pos.le
        have hmul := mul_le_mul_of_nonneg_left hD hnn
        have hrew : c_lo * min t 1 * S.energyExcess =
            (S.c_hinge / 2) * min t 1 * (S.energyExcess / S.c_ed_hi) := by
          dsimp only [c_lo]; ring
        linarith
      exact h2.trans h1
    -- Upper bound: infChord t - t ≤ meanChord t cartanMap - t ≤ c_hi * min t 1 * energyExcess.
    have hupper : infChord t - t ≤ c_hi * min t 1 * S.energyExcess := by
      rw [hinf_eq]
      have hle_cartan : meanChord t g₀ ≤ meanChord t S.cartanMap := hg₀ S.cartanMap
      have hcu := S.cartan_upper t ht
      have hD : S.angDetExcess ≤ S.energyExcess / S.c_ed_lo :=
        (le_div_iff₀ S.hc_ed_lo).mpr (by linarith [S.energy_ge_D])
      have h2 : S.c_upper * min t 1 * S.angDetExcess ≤ c_hi * min t 1 * S.energyExcess := by
        have hnn : 0 ≤ S.c_upper * min t 1 := mul_nonneg S.hc_upper.le hmin_pos.le
        have hmul := mul_le_mul_of_nonneg_left hD hnn
        have hrew : c_hi * min t 1 * S.energyExcess =
            S.c_upper * min t 1 * (S.energyExcess / S.c_ed_lo) := by
          dsimp only [c_hi]; ring
        linarith
      dsimp only [meanChord] at hle_cartan ⊢
      linarith
    exact ⟨⟨g₀, hinf_eq.symm, hg₀⟩, hlower, hupper⟩
  refine ⟨c_lo, c_hi, hc_lo_pos, hc_hi_pos, hmain, ?_, ?_⟩
  · -- S.IsIsometric ↔ ∃ t > 0, infChord t = t
    rw [S.isometric_iff_energy_zero]
    constructor
    · intro he0
      refine ⟨1, zero_lt_one, ?_⟩
      obtain ⟨_, hlo, hhi⟩ := hmain 1 zero_lt_one
      rw [he0, mul_zero] at hlo hhi
      linarith
    · rintro ⟨t, ht, heq⟩
      obtain ⟨_, hlo, _⟩ := hmain t ht
      have heq' : infChord t = t := heq
      rw [heq', sub_self] at hlo
      have hpos : 0 < c_lo * min t 1 := mul_pos hc_lo_pos (lt_min ht zero_lt_one)
      have he_le : S.energyExcess ≤ 0 := nonpos_of_mul_nonpos_right hlo hpos
      linarith [S.energyExcess_nonneg]
  · -- S.IsIsometric ↔ ∀ t > 0, infChord t = t
    rw [S.isometric_iff_energy_zero]
    constructor
    · intro he0 t ht
      obtain ⟨_, hlo, hhi⟩ := hmain t ht
      rw [he0, mul_zero] at hlo hhi
      linarith
    · intro hall
      have h1 : infChord 1 = 1 := hall 1 zero_lt_one
      obtain ⟨_, hlo, _⟩ := hmain 1 zero_lt_one
      rw [h1, sub_self] at hlo
      have hpos : 0 < c_lo * min (1 : ℝ) 1 := by simpa using hc_lo_pos
      have he_le : S.energyExcess ≤ 0 := nonpos_of_mul_nonpos_right hlo hpos
      linarith [S.energyExcess_nonneg]

/-! ## Part 2: Calculus of `Phi(s) = min(s^2, s)` and Theorem II(2) (`endpointderivative`) -/

theorem Phi_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ Phi s :=
  le_min (sq_nonneg s) hs

theorem Phi_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : Phi a ≤ Phi b :=
  min_le_min (by nlinarith) hab

theorem Phi_doubling {s : ℝ} (hs : 0 ≤ s) : Phi (2 * s) ≤ 4 * Phi s := by
  unfold Phi
  rcases le_total (s ^ 2) s with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by nlinarith)
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by linarith)

theorem Phi_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Phi (a + b) ≤ 4 * (Phi a + Phi b) := by
  rcases le_total a b with h | h
  · have h1 : Phi (a + b) ≤ Phi (2 * b) := Phi_mono (by linarith) (by linarith)
    have h2 : Phi (2 * b) ≤ 4 * Phi b := Phi_doubling hb
    linarith [Phi_nonneg ha]
  · have h1 : Phi (a + b) ≤ Phi (2 * a) := Phi_mono (by linarith) (by linarith)
    have h2 : Phi (2 * a) ≤ 4 * Phi a := Phi_doubling ha
    linarith [Phi_nonneg hb]

/-- Sharp quadratic-to-linear deficit bound: if `d ≤ v^2 / 2` and `d ≤ 2 * v` for `v ≥ 0`,
then `d ≤ 2 * Phi v`. -/
theorem deficit_le_two_Phi {d v : ℝ} (_hv : 0 ≤ v) (hsq : d ≤ v ^ 2 / 2) (hlin : d ≤ 2 * v) :
    d ≤ 2 * Phi v := by
  unfold Phi
  rcases le_total (v ^ 2) v with h | h
  · rw [min_eq_left h]; linarith [sq_nonneg v]
  · rw [min_eq_right h]; linarith

/-- Exact real inner-product space inequality from Section 9 (`endpointderivative`):
for any vector `z` and any unit vector `u` (`‖u‖ = 1`),
`‖z‖ - ⟪z, u⟫ ≤ ‖z - u‖^2 / 2`, `‖z‖ - ⟪z, u⟫ ≤ 2 * ‖z - u‖`, and hence
`‖z‖ - ⟪z, u⟫ ≤ 2 * Phi ‖z - u‖`. -/
theorem inner_deficit_le_two_Phi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z u : E) (hu : ‖u‖ = 1) :
    ‖z‖ - inner ℝ z u ≤ ‖z - u‖ ^ 2 / 2 ∧
    ‖z‖ - inner ℝ z u ≤ 2 * ‖z - u‖ ∧
    ‖z‖ - inner ℝ z u ≤ 2 * Phi ‖z - u‖ := by
  have hsq_id : ‖z - u‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z u + ‖u‖ ^ 2 := norm_sub_sq_real z u
  rw [hu, one_pow] at hsq_id
  have h1 : ‖z‖ - inner ℝ z u ≤ ‖z - u‖ ^ 2 / 2 := by
    have hnn : 0 ≤ (‖z‖ - 1) ^ 2 := sq_nonneg _
    linarith
  have h2 : ‖z‖ - inner ℝ z u ≤ 2 * ‖z - u‖ := by
    have htri : ‖z‖ - 1 ≤ ‖z - u‖ := by
      have := norm_sub_norm_le z u
      rwa [hu] at this
    have hcs : inner ℝ (u - z) u ≤ ‖u - z‖ * ‖u‖ := real_inner_le_norm (u - z) u
    rw [hu, mul_one, norm_sub_rev, inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow] at hcs
    linarith
  exact ⟨h1, h2, deficit_le_two_Phi (norm_nonneg _) h1 h2⟩

/-- Pointwise Cauchy–Schwarz split at `|β| = 1` from Section 9 (`endpointderivative`,
"Inserting the speed in the measure"): for `0 ≤ θ ≤ M_θ`,
`|β| * √θ ≤ (1 / 2 + √M_θ) * Phi |β| + (1 / 2) * θ`. -/
theorem speed_insertion_pointwise_split {β θ Mθ : ℝ} (hθ : 0 ≤ θ) (hθM : θ ≤ Mθ) :
    |β| * Real.sqrt θ ≤ (1 / 2 + Real.sqrt Mθ) * Phi |β| + (1 / 2) * θ := by
  have hrt_le : Real.sqrt θ ≤ Real.sqrt Mθ := Real.sqrt_le_sqrt hθM
  have hrt_nn : 0 ≤ Real.sqrt θ := Real.sqrt_nonneg θ
  have hrtM_nn : 0 ≤ Real.sqrt Mθ := Real.sqrt_nonneg Mθ
  rcases le_total |β| 1 with hle | hge
  · have hPhi : Phi |β| = |β| ^ 2 := min_eq_left (by nlinarith [abs_nonneg β])
    rw [hPhi]
    have hsq : 0 ≤ (|β| - Real.sqrt θ) ^ 2 := sq_nonneg _
    have hrt_sq : (Real.sqrt θ) ^ 2 = θ := Real.sq_sqrt hθ
    have h1 : |β| * Real.sqrt θ ≤ (1 / 2 : ℝ) * |β| ^ 2 + (1 / 2 : ℝ) * θ := by nlinarith
    have h2 : 0 ≤ Real.sqrt Mθ * |β| ^ 2 := mul_nonneg hrtM_nn (sq_nonneg _)
    linarith
  · have hPhi : Phi |β| = |β| := min_eq_right (by nlinarith [abs_nonneg β])
    rw [hPhi]
    have h1 : |β| * Real.sqrt θ ≤ |β| * Real.sqrt Mθ :=
      mul_le_mul_of_nonneg_left hrt_le (abs_nonneg β)
    have h2 : 0 ≤ (1 / 2 : ℝ) * |β| + (1 / 2 : ℝ) * θ := by linarith [abs_nonneg β]
    linarith

/-- **Theorem II(2) (`main:mean`(2) / Theorem `endpointderivative`)**:
There exist constants `c_lo, c_hi > 0` depending only on the geometric constants of
`MeanSpeedSetting` (independent of `g`, its Lipschitz constant, and its displacement) such that
for every locally Lipschitz equivariant map `g`:
`c_lo * (e_excess + ∫ (Phi r + Phi |dg - P dF|) dν) ≤ (∫ |dg(v)| dμ - 1) ≤
 c_hi * (e_excess + ∫ (Phi r + Phi |dg - P dF|) dν)`. -/
theorem theorem_II_part2_mean_speed (S : MeanSpeedSetting) :
    letI := S.measM
    letI := S.measSM
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ g : S.LipMap,
        c_lo * (S.energyExcess +
            ∫ x, (Phi (S.distToHarmonic g x) + Phi (S.diffErr g x)) ∂S.ν) ≤
          (∫ v, S.speed g v ∂S.μ) - 1 ∧
        (∫ v, S.speed g v ∂S.μ) - 1 ≤
          c_hi * (S.energyExcess +
            ∫ x, (Phi (S.distToHarmonic g x) + Phi (S.diffErr g x)) ∂S.ν) := by
  let _ := S.measM
  let _ := S.measSM
  let _ := S.probM
  let _ := S.probSM
  refine ⟨S.c_lower, 2 * S.c_tri, S.hc_lower, by linarith [S.hc_tri], fun g => ?_⟩
  have hdef_eq : (∫ v, S.speed g v ∂S.μ) - 1 =
      ∫ v, (S.speed g v - S.innerProj g v) ∂S.μ := by
    rw [integral_sub (S.speed_integrable g) (S.innerProj_integrable g),
        S.integral_innerProj_eq_one g]
  rw [hdef_eq]
  constructor
  · exact S.deficit_lower g
  · have hpt : ∀ v : S.SM, S.speed g v - S.innerProj g v ≤ 2 * Phi (S.vecErr g v) := fun v =>
      deficit_le_two_Phi (S.vecErr_nonneg g v) (S.deficit_le_half_sq g v)
        (S.deficit_le_two_norm g v)
    have hint_le : ∫ v, (S.speed g v - S.innerProj g v) ∂S.μ ≤
        ∫ v, (2 * Phi (S.vecErr g v)) ∂S.μ :=
      integral_mono ((S.speed_integrable g).sub (S.innerProj_integrable g))
        ((S.Phi_vec_integrable g).const_mul 2) hpt
    rw [integral_const_mul] at hint_le
    have htri := S.integral_Phi_vec_le g
    linarith

end MarkedLengthMaps
