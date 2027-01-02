-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Core definitions and typed inputs for Marked Length Spectrum Maps

*A Continuous Equivariant Map That Never Shortens One Distance Is an Isometry,
Given Equal Marked Lengths in Negative Curvature* (Dave Goel, v1).

All definitions and structures referenced by the nine compared headline theorems
(covering Main Theorems I–VI of the introduction) live in this single file so
that `RegistryChallenge.lean` and the proof modules share identical elaborated
signatures. Cited published theorems and standard Riemannian / dynamical
foundations appear as explicitly typed fields—never as custom axioms.
-/

@[expose] public section

open MeasureTheory Set Filter

namespace MarkedLengthMaps

/-! ## Elementary auxiliary functions -/

/-- The quadratic-to-linear comparison function `Φ(s) = min (s ^ 2) s` from Theorem II(2). -/
def Phi (s : ℝ) : ℝ := min (s ^ 2) s

/-- The positive part `x₊ = max x 0`. -/
def posPart (x : ℝ) : ℝ := max x 0

/-- The piecewise-linear cutoff ramp on `[a/2, a]` used in Theorem V (`fixedexit`). -/
noncomputable def exitRamp (a s : ℝ) : ℝ := max 0 (min 1 ((s - a / 2) / (a / 2)))

/-- The double-logarithmic denominator `log (2 + log (1 + H / (1 + log M₀)))` of Theorem VI(2). -/
noncomputable def doubleLogDenom (H M₀ : ℝ) : ℝ :=
  Real.log (2 + Real.log (1 + H / (1 + Real.log M₀)))

/-! ## Section 1: Data for Theorem I (`main:one` / `nonshort`) -/

/-- Setting for Theorem I: a continuous equivariant map `g : X → Y` between the universal covers
of two closed negatively curved manifolds with equal marked length spectra, together with the
geodesic flow `ψ` on `SY` (preserving Liouville probability `μY`), the Busemann offset function
`b_w(z) = β^X_{ξ_w}(z, q_w)`, and the cited topological/geometric ingredients used in Section 2
and Theorem `nonshort` (proper homotopy equivalence of mod-2 degree 1, smooth approximation and
regular-value preimage count, 1-Lipschitz Busemann cocycle, dense/ergodic flow continuity, and
hinge equality from [near, (23)-(24)] and [WPSmooth, Prop. 7.1-7.2]). -/
structure NonShorteningSetting where
  X : Type
  Y : Type
  SY : Type
  SN : Type
  [distX : MetricSpace X]
  [distY : MetricSpace Y]
  [measSN : MeasurableSpace SN]
  μN : Measure SN
  [probN : IsProbabilityMeasure μN]
  /-- Basepoint projection `SY → Y`. -/
  projY : SY → Y
  /-- Covering projection `SY → SN` from universal cover to compact unit tangent bundle `SN`. -/
  quotY : SY → SN
  quotY_surj : Function.Surjective quotY
  /-- Unit-speed geodesic flow `ψ_t` on `SY` and quotient flow `ψ̄_t` on `SN`. -/
  flowY : ℝ → SY → SY
  flowN : ℝ → SN → SN
  quotY_flow : ∀ (s : ℝ) (w : SY), quotY (flowY s w) = flowN s (quotY w)
  /-- Velocity reversal `w ↦ -w` on `SY`. -/
  revY : SY → SY
  /-- Time-preserving quotient flow preserving the Liouville probability `μN` on `SN`. -/
  flowN_mp : ∀ s : ℝ, MeasurePreserving (flowN s) μN μN
  /-- Along a unit-speed geodesic of time `s ≥ 0`, footpoints move by distance `s`. -/
  dist_proj_flowY : ∀ (s : ℝ) (w : SY), 0 ≤ s → dist (projY w) (projY (flowY s w)) = s
  /-- Busemann offset `b_w(z) = β^X_{ξ_w}(z, q_w)`. -/
  busemannOffset : SY → X → ℝ
  /-- 1-Lipschitz Busemann cocycle along the geodesic flow:
  `b_{ψ_s w}(z') ≥ b_w(z) + s - d_X(z, z')`. -/
  busemann_cocycle : ∀ (s : ℝ) (w : SY) (z z' : X),
    0 ≤ s → busemannOffset w z + s - dist z z' ≤ busemannOffset (flowY s w) z'
  /-- Opposite-end Busemann nonnegativity (from [near, (23)] and CAT(-1) comparison):
  `b_w(z) + b_{-w}(z) ≥ 0` for all `w` and `z`. -/
  busemann_rev_nonneg : ∀ (w : SY) (z : X), 0 ≤ busemannOffset w z + busemannOffset (revY w) z
  /-- Continuous equivariant map `g : X → Y`. -/
  g : X → Y
  g_continuous : Continuous g
  /-- Equivariance predicate (abstracted for the fixed marking). -/
  IsEquivariant : (X → Y) → Prop
  g_equivariant : IsEquivariant g
  /-- Predicate expressing that `g` is a lifted isometry and the marking is isometric. -/
  IsIsometricMarking : Prop
  /-- Fixed single test distance `t > 0`. -/
  t : ℝ
  ht_pos : 0 < t
  /-- Single-distance non-shortening hypothesis: `d_X(x, y) = t → d_Y(g x, g y) ≥ t`. -/
  nonshort : ∀ x y : X, dist x y = t → t ≤ dist (g x) (g y)
  /-- Properness / degree-1 mod 2 smooth regular-value approximation: for any center, there is a
  finite regular preimage set `K` of odd cardinality whose local mod-2 ball-degree `b : ZMod 2`
  is constant across centers `a ∈ K`, and whenever `b = 1`, the closed ball covering
  `g(B̄_X(x, t)) ⊇ B̄_Y(g x, t)` holds. -/
  regFiber : Type
  [regFintype : Fintype regFiber]
  [regDecEq : DecidableEq regFiber]
  regPoints : regFiber → X
  regFiber_odd : Odd (Fintype.card regFiber)
  regPoints_inj : Function.Injective regPoints
  localDegree : ZMod 2
  /-- Constant row parity of the symmetric relation `d_X(a, a') < t` on `regFiber`. -/
  row_parity : ∀ a : regFiber,
    (((Finset.univ.filter fun a' : regFiber => dist (regPoints a) (regPoints a') < t).card : ℕ) :
      ZMod 2) = localDegree
  /-- Local degree 1 on `B_X(x, t)` implies closed-ball surjectivity `g(B̄_X(x, t)) ⊇ B̄_Y(g x, t)`. -/
  ball_covering_of_deg_one : localDegree = 1 →
    ∀ (x : X) (y' : Y), dist (g x) y' ≤ t → ∃ x' : X, dist x x' ≤ t ∧ g x' = y'
  /-- Maximum Busemann offset `U(w) = max_{z ∈ g⁻¹(π w)} b_w(z)` on `SN` (descends from `SY`
  by equivariance of `g` and `h`). -/
  maxOffset : SN → ℝ
  maxOffset_integrable : Integrable maxOffset μN
  maxOffset_attained : ∀ w : SY, ∃ z : X, g z = projY w ∧ busemannOffset w z = maxOffset (quotY w)
  maxOffset_ge : ∀ (w : SY) (z : X), g z = projY w → busemannOffset w z ≤ maxOffset (quotY w)
  /-- Source unit tangent bundle `SX` with basepoint projection `projX`, geodesic flow `flowX`,
  reversal `revX`, and time-preserving reversal-commuting conjugacy `conj : SX → SY`
  ([Ha], [WP, §1.2], [WPSmooth, Thm. 1.1]). -/
  SX : Type
  projX : SX → X
  flowX : ℝ → SX → SX
  revX : SX → SX
  conj : SX → SY
  projX_rev : ∀ v : SX, projX (revX v) = projX v
  conj_flow : ∀ (r : ℝ) (v : SX), conj (flowX r v) = flowY r (conj v)
  conj_rev : ∀ v : SX, conj (revX v) = revY (conj v)
  /-- Any two points `x, x' : X` are joined by a unit-speed geodesic segment of length `dist x x'`. -/
  geodesic_join : ∀ x x' : X, ∃ v : SX, projX v = x ∧ projX (flowX (dist x x') v) = x'
  /-- Along a geodesic line in `Y`, the footpoints of `ψ_C w` and `ψ_C (-w)` are at distance `2 C`
  for `C ≥ 0` (reversal + distance minimization along lines in `Y`). -/
  dist_shift_rev : ∀ (C : ℝ) (w : SY), 0 ≤ C →
    dist (projY (flowY C w)) (projY (flowY C (revY w))) = 2 * C
  /-- Continuity / flow-ergodicity consequence of a.e. time-`t` invariance (`measurableshift`,
  `finitetimes`): if `U(ψ̄_t w̄) = U(w̄)` for `μN`-a.e. `w̄`, then `U` is constant everywhere. -/
  const_of_ae_flow_inv :
    (∀ᵐ w ∂μN, maxOffset (flowN t w) = maxOffset w) →
    ∃ C : ℝ, ∀ w : SN, maxOffset w = C
  /-- Hinge equality at constant offset `C ≥ 0` ([near, (23)-(24)]): if `maxOffset w̄ = C ≥ 0`
  for all `w̄`, then `g (projX v) = projY (flowY C (conj v))` for every `v : SX`. -/
  shift_formula_of_const_offset :
    ∀ C : ℝ, 0 ≤ C → (∀ w : SN, maxOffset w = C) →
      ∀ v : SX, g (projX v) = projY (flowY C (conj v))
  /-- At shift `0`, `flowY 0 = id`. -/
  flowY_zero : ∀ w : SY, flowY 0 w = w
  /-- An equivariant distance-preserving map `g` between universal covers realizes an isometric
  marking. -/
  isometric_of_isometry : Isometry g → IsIsometricMarking

/-! ## Section 2: Data for Theorem II (`main:mean` parts (1) and (2)) -/

/-- Setting for Theorem II(1): mean chord length `∫_{SM} d_Y(g x, g x_t) dμ` over measurable
equivariant maps `g`, using the Busemann displacement `β_g`, flow invariance of `μ`, reversal
involution `ι(v) = -φ_t v`, energy excess `e_excess`, and the comparisons with `𝒟_X` from
[tests, Thms. 193, 202, 221] and [BHlimits]. -/
structure MeanChordSetting where
  SM : Type
  [measSM : MeasurableSpace SM]
  μ : Measure SM
  [probSM : IsProbabilityMeasure μ]
  /-- Equivariant measurable map index type. -/
  Map : Type
  /-- Chord length `d_t(g; v) = d_Y(g(x), g(x_t))`. -/
  chordDist : ℝ → Map → SM → ℝ
  chordDist_nonneg : ∀ (t : ℝ) (g : Map) (v : SM), 0 ≤ chordDist t g v
  /-- Busemann displacement `β_g(v)`. -/
  busemann : Map → SM → ℝ
  /-- Geodesic flow `φ_t` on `SM` preserving `μ`. -/
  flow : ℝ → SM → SM
  flow_mp : ∀ t : ℝ, MeasurePreserving (flow t) μ μ
  /-- Reversal involution `ι_t(v) = -φ_t v` preserving `μ`. -/
  revFlow : ℝ → SM → SM
  revFlow_mp : ∀ t : ℝ, MeasurePreserving (revFlow t) μ μ
  /-- Energy excess `e_excess = (1/n) ∫ |dF|^2 dν - 1 ≥ 0` and angular determinant excess `D_X ≥ 0`. -/
  energyExcess : ℝ
  angDetExcess : ℝ
  energyExcess_nonneg : 0 ≤ energyExcess
  angDetExcess_nonneg : 0 ≤ angDetExcess
  /-- Isometric marking predicate. -/
  IsIsometric : Prop
  isometric_iff_energy_zero : IsIsometric ↔ energyExcess = 0
  /-- Equivalence `e_excess ≍ D_X` from `harmonicweight` and [tests, Thm. 193]. -/
  c_ed_lo : ℝ
  c_ed_hi : ℝ
  hc_ed_lo : 0 < c_ed_lo
  hc_ed_hi : 0 < c_ed_hi
  energy_ge_D : c_ed_lo * angDetExcess ≤ energyExcess
  energy_le_D : energyExcess ≤ c_ed_hi * angDetExcess
  /-- Forward and backward Busemann-chord errors `E_+(t, g, v) ≥ 0`, `E_-(t, g, v) ≥ 0`. -/
  errPlus : ℝ → Map → SM → ℝ
  errMinus : ℝ → Map → SM → ℝ
  errPlus_def : ∀ (t : ℝ) (g : Map) (v : SM),
    errPlus t g v = chordDist t g v + busemann g (flow t v) - busemann g v - t
  errPlus_nonneg : ∀ (t : ℝ) (g : Map) (v : SM), 0 < t → 0 ≤ errPlus t g v
  errMinus_nonneg : ∀ (t : ℝ) (g : Map) (v : SM), 0 < t → 0 ≤ errMinus t g v
  errMinus_eq_rev : ∀ (t : ℝ) (g : Map) (v : SM),
    errMinus t g v = errPlus t g (revFlow t v)
  /-- Integrability of `chordDist` and `busemann` for admissible maps. -/
  chordDist_integrable : ∀ (t : ℝ) (g : Map), 0 < t → Integrable (chordDist t g) μ
  busemann_integrable : ∀ g : Map, Integrable (busemann g) μ
  /-- Hinge lower bound on the symmetrized error `E_+ + E_-` (from `fixedchord` + [tests, Thm. 221]):
  `c_lo * min t 1 * D_X ≤ ∫ (E_+ + E_-) dμ`. -/
  c_hinge : ℝ
  hc_hinge : 0 < c_hinge
  sym_error_lower : ∀ (t : ℝ) (g : Map), 0 < t →
    c_hinge * min t 1 * angDetExcess ≤ ∫ v, (errPlus t g v + errMinus t g v) ∂μ
  /-- Explicit Cartan barycentre map `f_cartan` giving the uniform upper bound
  `∫ d_t(f_cartan) dμ - t ≤ c_upper * min t 1 * D_X`. -/
  cartanMap : Map
  c_upper : ℝ
  hc_upper : 0 < c_upper
  cartan_upper : ∀ t : ℝ, 0 < t →
    (∫ v, chordDist t cartanMap v ∂μ) - t ≤ c_upper * min t 1 * angDetExcess
  /-- Existence of an exact minimizer at every `t > 0` (from `chordexistence`). -/
  minimizer_exists : ∀ t : ℝ, 0 < t →
    ∃ g₀ : Map, ∀ g : Map, ∫ v, chordDist t g₀ v ∂μ ≤ ∫ v, chordDist t g v ∂μ

/-- Setting for Theorem II(2): mean speed minus one versus energy excess plus `Φ(r) + Φ(|dg - P dF|)`
for any locally Lipschitz equivariant map `g : X → Y`, with no uniform Lipschitz or displacement
bound on `g`. -/
structure MeanSpeedSetting where
  M : Type
  SM : Type
  [measM : MeasurableSpace M]
  [measSM : MeasurableSpace SM]
  ν : Measure M
  μ : Measure SM
  [probM : IsProbabilityMeasure ν]
  [probSM : IsProbabilityMeasure μ]
  /-- Locally Lipschitz equivariant map index type. -/
  LipMap : Type
  /-- Pointwise speed `|dg(v)| ≥ 0` on `SM`. -/
  speed : LipMap → SM → ℝ
  speed_nonneg : ∀ g v, 0 ≤ speed g v
  speed_integrable : ∀ g, Integrable (speed g) μ
  /-- Pointwise distance `r(x) = d_Y(F(x), g(x)) ≥ 0` on `M`. -/
  distToHarmonic : LipMap → M → ℝ
  distToHarmonic_nonneg : ∀ g x, 0 ≤ distToHarmonic g x
  /-- Pointwise differential error `|dg - P dF| ≥ 0` on `M`. -/
  diffErr : LipMap → M → ℝ
  diffErr_nonneg : ∀ g x, 0 ≤ diffErr g x
  /-- Pointwise fiberwise alignment error `|dg_x v - u_g(v)| ≥ 0` on `SM`, where `u_g(v)` is unit. -/
  vecErr : LipMap → SM → ℝ
  vecErr_nonneg : ∀ g v, 0 ≤ vecErr g v
  /-- Pointwise Busemann projection `⟨dg_x v, u_g(v)⟩` on `SM`. -/
  innerProj : LipMap → SM → ℝ
  innerProj_integrable : ∀ g, Integrable (innerProj g) μ
  /-- Mean of `⟨dg_x v, u_g(v)⟩` equals `1` (by Wu–Peng [WPSmooth, Prop. 7.2] and flow invariance). -/
  integral_innerProj_eq_one : ∀ g, ∫ v, innerProj g v ∂μ = 1
  /-- Pointwise vector inequality `|dg_x v| - ⟨dg_x v, u_g(v)⟩ ≤ 2 Φ(|dg_x v - u_g(v)|)` follows
  from Euclidean geometry; here we link `|dg_x v| - ⟨dg_x v, u_g(v)⟩` to `vecErr` via the exact
  Cauchy–Schwarz / quadratic identity `2 * (|z| - ⟨z, u⟩) ≤ |z - u|^2` and `≤ 2 * |z - u|`. -/
  deficit_le_half_sq : ∀ g v, speed g v - innerProj g v ≤ (vecErr g v) ^ 2 / 2
  deficit_le_two_norm : ∀ g v, speed g v - innerProj g v ≤ 2 * vecErr g v
  /-- Energy excess `e_excess ≥ 0`. -/
  energyExcess : ℝ
  energyExcess_nonneg : 0 ≤ energyExcess
  /-- Integrability of `Φ(r)`, `Φ(|dg - P dF|)`, and `Φ(vecErr)`. -/
  Phi_dist_integrable : ∀ g, Integrable (fun x => Phi (distToHarmonic g x)) ν
  Phi_diff_integrable : ∀ g, Integrable (fun x => Phi (diffErr g x)) ν
  Phi_vec_integrable : ∀ g, Integrable (fun v => Phi (vecErr g v)) μ
  /-- Triangle comparison relating `∫ Φ(|dg_x v - u_g(v)|) dμ` to
  `e_excess + ∫ (Φ(r) + Φ(|dg - P dF|)) dν` (using `|P u_F - u_g| ≤ min 2 (k r)` and
  `harmonicgap` / `harmonicweight`). -/
  c_tri : ℝ
  hc_tri : 0 < c_tri
  integral_Phi_vec_le : ∀ g,
    ∫ v, Phi (vecErr g v) ∂μ ≤
      c_tri * (energyExcess + ∫ x, (Phi (distToHarmonic g x) + Phi (diffErr g x)) ∂ν)
  /-- Lower bound from Busemann test (`firstpower`) + speed-insertion + second Riesz transform
  recovery of the scalar conformal part (`endpointderivative`, [CZ]):
  `c_lower * (e_excess + ∫ (Φ(r) + Φ(|dg - P dF|)) dν) ≤ ∫ (speed g v - innerProj g v) dμ`. -/
  c_lower : ℝ
  hc_lower : 0 < c_lower
  deficit_lower : ∀ g,
    c_lower * (energyExcess + ∫ x, (Phi (distToHarmonic g x) + Phi (diffErr g x)) ∂ν) ≤
      ∫ v, (speed g v - innerProj g v) ∂μ

/-! ## Section 3: Data for Theorem III (`main:short` / `chordexistence`, `chordsmooth`,
`uniformposition`, `loggradient`) -/

/-- Setting for Theorem III: squared-chord energy `Q_t(g) = ∫ d_Y(g x, g x_t)^2 dμ`,
CAT(0)/Hadamard midpoint convexity yielding a.e. uniqueness, smooth representative `j_t`,
and the localized cancellation / absorption estimates of Theorems `uniformposition` and
`loggradient` yielding `sup_X d_Y(j_t, F) ≤ C t^2` and `sup_X |dj_t - P dF| ≤ C t^2 log(1/t)`. -/
structure ShortChordSetting where
  M : Type
  X : Type
  Y : Type
  [measM : MeasurableSpace M]
  ν : Measure M
  [probM : IsProbabilityMeasure ν]
  [distY : MetricSpace Y]
  /-- Measurable equivariant map type with evaluation on basepoints `M` and lifted points `X`. -/
  Map : Type
  evalBase : Map → M → Y
  evalLift : Map → X → Y
  /-- Smoothness predicate on representatives. -/
  IsSmooth : Map → Prop
  /-- Harmonic map `F`. -/
  harmonicMap : Map
  /-- Mean squared chord functional `Q_t(g) = ∫_{SM} d_Y(g x, g x_t)^2 dμ`. -/
  quadEnergy : ℝ → Map → ℝ
  /-- Geodesic midpoint map `mid g₁ g₂` of two equivariant maps in the Hadamard space `Y`. -/
  midMap : Map → Map → Map
  /-- Strict CAT(0) / negative-curvature midpoint convexity of `Q_t`:
  `Q_t(mid g₁ g₂) + c_conv(t) * ∫ d_Y(g₁ x, g₂ x)^2 dν ≤ (Q_t(g₁) + Q_t(g₂)) / 2`. -/
  convConst : ℝ → ℝ
  convConst_pos : ∀ t : ℝ, 0 < t → 0 < convConst t
  distSq_integrable : ∀ g₁ g₂ : Map,
    Integrable (fun x => (dist (evalBase g₁ x) (evalBase g₂ x)) ^ 2) ν
  midpoint_convex : ∀ (t : ℝ) (g₁ g₂ : Map), 0 < t →
    quadEnergy t (midMap g₁ g₂) +
        convConst t * ∫ x, (dist (evalBase g₁ x) (evalBase g₂ x)) ^ 2 ∂ν ≤
      (quadEnergy t g₁ + quadEnergy t g₂) / 2
  /-- Existence of a smooth minimizer `j_t` for every `t > 0` (`chordexistence`, `chordsmooth`). -/
  minimizer : ℝ → Map
  minimizer_isMin : ∀ (t : ℝ) (g : Map), 0 < t → quadEnergy t (minimizer t) ≤ quadEnergy t g
  minimizer_smooth : ∀ t : ℝ, 0 < t → IsSmooth (minimizer t)
  /-- Pointwise differential error `|dj_t(x) - P_{F j_t} dF(x)| ≥ 0` on `X`. -/
  diffErrAt : ℝ → X → ℝ
  diffErrAt_nonneg : ∀ (t : ℝ) (x : X), 0 ≤ diffErrAt t x
  /-- Uniform short-time threshold `t₀ ∈ (0, 1)` and constants from `uniformposition` /
  `loggradient`. -/
  t₀ : ℝ
  ht₀_pos : 0 < t₀
  ht₀_lt_one : t₀ < 1
  /-- Localized energy quantities `M(t) ≥ sup_X d_Y(j_t, F)` and `I(t) ≥ 0` in `uniformposition`. -/
  posSup : ℝ → ℝ
  localDir : ℝ → ℝ
  posSup_nonneg : ∀ t : ℝ, 0 ≤ posSup t
  localDir_nonneg : ∀ t : ℝ, 0 ≤ localDir t
  dist_le_posSup : ∀ (t : ℝ) (x : X), 0 < t → t ≤ t₀ →
    dist (evalLift (minimizer t) x) (evalLift harmonicMap x) ≤ posSup t
  /-- Key inequality of `uniformposition` (combining coercivity + localized cancellation (B)):
  `c_pos * t^2 * M^2 + c_I * I ≤ C_pos * t^4 * M + C_cross * t^3 * √I` for `0 < t ≤ t₀`. -/
  c_pos : ℝ
  c_I : ℝ
  C_pos : ℝ
  C_cross : ℝ
  hc_pos : 0 < c_pos
  hc_I : 0 < c_I
  hC_pos : 0 ≤ C_pos
  hC_cross : 0 ≤ C_cross
  pos_bootstrap_ineq : ∀ t : ℝ, 0 < t → t ≤ t₀ →
    c_pos * t ^ 2 * (posSup t) ^ 2 + c_I * localDir t ≤
      C_pos * t ^ 4 * posSup t + C_cross * t ^ 3 * Real.sqrt (localDir t)
  /-- Transported oscillation `D_t ≥ 0` and local test parameter `R > 0` from `loggradient` (E). -/
  oscD : ℝ → ℝ
  oscD_nonneg : ∀ t : ℝ, 0 ≤ oscD t
  R_test : ℝ
  C_osc1 : ℝ
  C_osc2 : ℝ
  C_grad : ℝ
  hR_pos : 0 < R_test
  hC_osc1 : 0 ≤ C_osc1
  hC_osc2 : 0 ≤ C_osc2
  hC_grad : 0 ≤ C_grad
  h_absorb : C_osc2 * R_test ≤ 1 / 2
  /-- Local test estimate (E) with `‖dG‖₁ ≤ C log(1/t)` yields
  `D_t ≤ C_osc1 * t^3 * log(1/t) + C_osc2 * R_test * D_t`. -/
  osc_absorption_ineq : ∀ t : ℝ, 0 < t → t ≤ t₀ →
    oscD t ≤ C_osc1 * t ^ 3 * Real.log (1 / t) + C_osc2 * R_test * oscD t
  /-- Joining expansion (`loggradient`): `|dj_t(x) - P dF(x)| ≤ C_grad * (posSup t + D_t / t)`. -/
  diffErr_le_osc : ∀ (t : ℝ) (x : X), 0 < t → t ≤ t₀ →
    diffErrAt t x ≤ C_grad * (posSup t + oscD t / t)

/-! ## Section 4: Data for Theorem IV (`main:loops` / `regularzero`, `regularloops`) -/

/-- Setting for Theorem IV: non-isometric marked pair, compact coordinate box `B × [-b, b]`,
conjugacy classes of `π₁(M)` with closed geodesic lengths `ℓ(γ) > 0`, based loop lengths
`d_X(z, γ z)` and `d_Y(F z, γ F z)`, and the transverse zero / exponential approximation
estimates of Theorems `regularzero` and `regularloops`. -/
structure RegularLoopsSetting where
  /-- Non-isometric marking hypothesis. -/
  NotIsometric : Prop
  notIsometric : NotIsometric
  /-- Nontrivial conjugacy classes and group elements `Γ` with powers `pow γ i` (`i ≥ 1`). -/
  ConjClass : Type
  Elem : Type
  inClass : Elem → ConjClass → Prop
  elemPow : Elem → ℕ → Elem
  closedLen : Elem → ℝ
  closedLen_pos : ∀ γ : Elem, 0 < closedLen γ
  /-- Coordinate box `B × [-b, b]` in `X`. -/
  BaseBox : Type
  b_box : ℝ
  hb_pos : 0 < b_box
  /-- Based loop lengths `d_X(z, γ z)` and `d_Y(F z, γ F z)` on `B × ℝ`. -/
  lenX : Elem → BaseBox → ℝ → ℝ
  lenY : Elem → BaseBox → ℝ → ℝ
  /-- Limiting reference function `h_ref(x, s)` (representing `2 β(z, ξ)` from `regularzero`)
  with uniform positive last-coordinate derivative `≥ 2 c_ref` and crossing `0` inside `[-b, b]`. -/
  h_ref : BaseBox → ℝ → ℝ
  c_ref : ℝ
  hc_ref_pos : 0 < c_ref
  h_ref_cont : ∀ x : BaseBox, ContinuousOn (h_ref x) (Icc (-b_box) b_box)
  h_ref_deriv_ge : ∀ (x : BaseBox) (s : ℝ), s ∈ Icc (-b_box) b_box →
    ∃ d : ℝ, HasDerivAt (h_ref x) d s ∧ 2 * c_ref ≤ d
  h_ref_lower_end : ∀ x : BaseBox, h_ref x (-b_box) ≤ -(c_ref * b_box)
  h_ref_upper_end : ∀ x : BaseBox, c_ref * b_box ≤ h_ref x b_box
  /-- Representative selection and exponential `C^1` proximity (`regularloops`):
  for every `T ≥ T_min` and every conjugacy class `K`, there exists `γ ∈ K` such that
  for all powers `i ≥ 1`, `|d_X(z, γ^i z) - ℓ(γ^i) - 2 T| ≤ 2 W` and
  `f_{γ,i}(x, s) := lenY (γ^i) x s - lenX (γ^i) x s` satisfies `C^1` approximation to `h_ref`
  with error `C_exp * (e^{-T} + e^{-T - i ℓ(γ)})`. -/
  W_box : ℝ
  hW_pos : 0 < W_box
  T_min : ℝ
  hT_min_pos : 0 < T_min
  C_exp : ℝ
  hC_exp_nonneg : 0 ≤ C_exp
  select_rep : ∀ (T : ℝ), T_min ≤ T → ∀ K : ConjClass,
    ∃ γ : Elem, inClass γ K ∧
      ∀ (i : ℕ), 1 ≤ i →
        (∀ (x : BaseBox) (s : ℝ), s ∈ Icc (-b_box) b_box →
          |lenX (elemPow γ i) x s - closedLen (elemPow γ i) - 2 * T| ≤ 2 * W_box) ∧
        (∀ x : BaseBox,
          ContinuousOn (fun s => lenY (elemPow γ i) x s - lenX (elemPow γ i) x s)
            (Icc (-b_box) b_box)) ∧
        (∀ (x : BaseBox) (s : ℝ), s ∈ Icc (-b_box) b_box →
          |((lenY (elemPow γ i) x s - lenX (elemPow γ i) x s) - h_ref x s)| ≤
            C_exp * (Real.exp (-T) + Real.exp (-T - (i : ℝ) * closedLen γ))) ∧
        (∀ (x : BaseBox) (s : ℝ), s ∈ Icc (-b_box) b_box →
          ∃ d_f d_h : ℝ,
            HasDerivAt (fun u => lenY (elemPow γ i) x u - lenX (elemPow γ i) x u) d_f s ∧
            HasDerivAt (h_ref x) d_h s ∧
            |d_f - d_h| ≤ C_exp * (Real.exp (-T) + Real.exp (-T - (i : ℝ) * closedLen γ)))

/-! ## Section 5: Data for Theorem VI(1) (`main:tools`(1) / `graphlift`) -/

/-- Setting for Theorem VI(1) (`graphlift`): complete simply connected nonpositively curved
manifolds `X, Y`, a continuous proper degree-1-mod-2 map `g : X → Y` satisfying
`d_X(x, x') = t → d_Y(g x, g x') ≥ s`, plus the finite-graph parity and compactness bridge.
The 2-group orbit-stabilizer parity theorem, transitive 2-group graph lifting, and geodesic
subdivision floor bound are proved directly in `MarkedLengthMaps/TheoremTools.lean`. -/
structure GraphLiftSetting where
  X : Type
  Y : Type
  [distX : MetricSpace X]
  [distY : MetricSpace Y]
  [measX : MeasurableSpace X]
  [measY : MeasurableSpace Y]
  g : X → Y
  g_continuous : Continuous g
  s : ℝ
  t : ℝ
  hs_pos : 0 < s
  ht_pos : 0 < t
  /-- Single-distance lower bound: `d_X(x, x') = t → d_Y(g x, g x') ≥ s`. -/
  sep : ∀ x x' : X, dist x x' = t → s ≤ dist (g x) (g x')
  /-- Geodesic midpoint / subdivision property of `Y` (complete Riemannian manifold):
  for any `y, y' : Y` and integer `m ≥ 1`, there is a chain `y = p_0, ..., p_m = y'`
  with consecutive distances `≤ dist y y' / m`. -/
  geodesic_chain : ∀ (y y' : Y) (m : ℕ), 1 ≤ m →
    ∃ c : Fin (m + 1) → Y, c 0 = y ∧ c ⟨m, Nat.lt_succ_self m⟩ = y' ∧
      ∀ k : Fin m, dist (c k.castSucc) (c k.succ) ≤ dist y y' / (m : ℝ)
  /-- Finite regular-value fiber witness (`Odd (Fintype.card K)`) and finite-to-global Borel
  compactness bridge (from the Magnus mod-2 finite 2-group graph enlargement + diagonal
  extraction on a countable dense subset + measurable cluster selection). -/
  borel_of_twoGroup_parity :
    (∀ (G I K : Type) [Group G] [Fintype G] [Fintype I] [DecidableEq I]
      [Fintype K] [DecidableEq K] [MulAction G I]
      (k : ℕ) (_hG : Fintype.card G = 2 ^ k)
      (_hTrans : MulAction.IsPretransitive G I)
      (E : I → I → Prop) [DecidableRel E]
      (_hE_inv : ∀ (γ : G) (a b : I), E a b ↔ E (γ • a) (γ • b))
      (pts : K → X) (_hK_odd : Odd (Fintype.card K)),
      Odd (Nat.card {x : I → K // ∀ a b : I, E a b → dist (pts (x a)) (pts (x b)) < t})) →
    ∃ f : Y → X, Measurable f ∧ (∀ y : Y, g (f y) = y) ∧
      (∀ y y' : Y, dist y y' < s → dist (f y) (f y') < t)

/-! ## Section 6: Data for Theorem VI(2) (`main:tools`(2) / `confinedexit`) -/

/-- Setting for Theorem VI(2) (`confinedexit`): closed negatively curved manifold `M`,
closed `K ⊂ M` with neighborhood volume fraction `p = ν(N_{10}(K))`, Hölder function
`g : SM → [0, 1]` vanishing outside `K` with exponent `α ∈ (0, 1]` and constant `M₀ ≥ 1`,
coupled basepoint-direction law `ζ` for independent directions `(v, w)` at a random basepoint,
and the multiscale dyadic comparison inequalities of `confinedexit`. -/
structure ConfinedExitSetting where
  SM : Type
  [measSM : MeasurableSpace SM]
  /-- Coupled law `ζ` of `(v, w)` (random basepoint + two independent random directions). -/
  ζ : Measure (SM × SM)
  [probZeta : IsProbabilityMeasure ζ]
  /-- Geodesic flow `φ_t` on `SM`. -/
  flow : ℝ → SM → SM
  /-- Volume fraction `p = ν(N_{10}(K)) ≥ 0`. -/
  p : ℝ
  hp_nonneg : 0 ≤ p
  /-- Hölder exponent `α ∈ (0, 1]` and constant `M₀ ≥ 1`. -/
  α : ℝ
  M₀ : ℝ
  hα_pos : 0 < α
  hα_le_one : α ≤ 1
  hM₀_ge_one : 1 ≤ M₀
  /-- Observable `g : SM → [0, 1]`. -/
  g : SM → ℝ
  g_nonneg : ∀ v, 0 ≤ g v
  g_le_one : ∀ v, g v ≤ 1
  /-- Orbit minimum `f_H(v) = inf_{0 ≤ t ≤ H} g(φ_t v)`. -/
  orbitMin : ℝ → SM → ℝ
  orbitMin_le : ∀ (H : ℝ) (v : SM) (t : ℝ), 0 ≤ t → t ≤ H → orbitMin H v ≤ g (flow t v)
  orbitMin_eq_one_of_forall : ∀ (H : ℝ) (v : SM), 0 ≤ H →
    (∀ t : ℝ, 0 ≤ t → t ≤ H → g (flow t v) = 1) → orbitMin H v = 1
  orbitMin_nonneg : ∀ (H : ℝ) (v : SM), 0 ≤ orbitMin H v
  orbitMin_le_one : ∀ (H : ℝ) (v : SM), orbitMin H v ≤ 1
  /-- Integrability of `(f_H(v) - g(w))_+`. -/
  transfer_integrable : ∀ H : ℝ, 1 ≤ H →
    Integrable (fun vw : SM × SM => posPart (orbitMin H vw.1 - g vw.2)) ζ
  /-- Measurability of the stay-one-vs-zero event. -/
  event_measurable : ∀ H : ℝ, 1 ≤ H →
    MeasurableSet {vw : SM × SM | (∀ t : ℝ, 0 ≤ t → t ≤ H → g (flow t vw.1) = 1) ∧ g vw.2 = 0}
  /-- Trivial mass bound `∫ (f_H(v) - g(w))_+ dζ ≤ p` (since `g` vanishes outside `K`). -/
  transfer_le_p : ∀ H : ℝ, 1 ≤ H →
    ∫ vw, posPart (orbitMin H vw.1 - g vw.2) ∂ζ ≤ p
  /-- Multiscale dyadic comparison constants (depending only on `d, k, α`) from `confinedexit`:
  for large `H / H₀` (where `H₀ = 1 + log M₀`), setting `ε = 1 / log (1 + H / H₀)`, there exist
  a dyadic factor `s ∈ (0, 1)`, initial scale `h₀ ∈ (0, 1]`, exponent `γ ∈ (0, 1)`, amplification
  `C₀ ≥ 2` with `C₀ * s^(γ/2) ≤ 1/2`, scale count `N` with `c_N * log(2 + log(1 + H/H₀)) ≤ N + 1`,
  pair functional `Q : ℕ → ℝ`, and defect budget `e : ℕ → ℝ` satisfying the dyadic iteration
  of `confinedexit`. -/
  c_Q : ℝ
  C_Q : ℝ
  C₀ : ℝ
  s_dyad : ℝ
  h₀ : ℝ
  γ : ℝ
  C_s : ℝ
  c_N : ℝ
  H_thresh : ℝ
  hc_Q : 0 < c_Q
  hC_Q : 0 ≤ C_Q
  hC₀_ge : 2 ≤ C₀
  hs_pos : 0 < s_dyad
  hs_lt_one : s_dyad < 1
  hh₀_pos : 0 < h₀
  hh₀_le_one : h₀ ≤ 1
  hγ_pos : 0 < γ
  hγ_lt_one : γ < 1
  hC_s : 0 ≤ C_s
  hc_N : 0 < c_N
  hH_thresh : 1 ≤ H_thresh
  h_contraction : C₀ * s_dyad ^ (γ / 2) ≤ 1 / 2
  dyadic_data : ∀ H : ℝ, H_thresh * (1 + Real.log M₀) ≤ H →
    let U := ∫ vw, posPart (orbitMin H vw.1 - g vw.2) ∂ζ
    let ε := 1 / Real.log (1 + H / (1 + Real.log M₀))
    ∃ (N M : ℕ) (Q e : ℕ → ℝ),
      1 ≤ M ∧
      M ≤ N ∧
      2 * (M : ℝ) ≤ γ * (N : ℝ) ∧
      c_N * doubleLogDenom H M₀ ≤ (M : ℝ) ∧
      ε ≤ (h₀ * s_dyad ^ N) ^ γ ∧
      (∀ i : ℕ, 0 ≤ Q i) ∧
      (∀ i : ℕ, 0 ≤ e i) ∧
      (Finset.sum (Finset.range N) e ≤ C_s * p) ∧
      (∀ i : ℕ, i < M → c_Q * (h₀ * s_dyad ^ i) * U ≤ Q i) ∧
      (Q N ≤ C_Q * p * (h₀ * s_dyad ^ N) ^ γ + C_Q * p * ε) ∧
      (∀ i : ℕ, i < N → Q i ≤ C₀ * Q (i + 1) + (h₀ * s_dyad ^ i) * e i + C_s * p * ε)

/-! ## Section 7: Data for Theorem V (`main:cross` parts (1) and (2) / `fixedexit`) -/

/-- Setting for Theorem V (`fixedexit`): non-isometric marked pair, Busemann displacement `β`
of the harmonic map `F` with geodesic derivative `β_dot`, coupled law `ζ` projecting to `μ`
on the first coordinate, two-cap mass `≥ 2 c_cap D_X` from `trajectoryflux`, neighborhood volume
bound `p ≤ C_nbhd(a) D_X`, and the coarea/FTC crossing identity along trajectories descending
from `b` to `a`. -/
structure LevelCrossingSetting where
  SM : Type
  [measSM : MeasurableSpace SM]
  μ : Measure SM
  ζ : Measure (SM × SM)
  [probSM : IsProbabilityMeasure μ]
  [probZeta : IsProbabilityMeasure ζ]
  /-- First-marginal projection of `ζ` is `μ`. -/
  zeta_fst_le : ∀ S : Set SM, MeasurableSet S →
    ζ (S ×ˢ (univ : Set SM)) = μ S
  /-- Geodesic flow `φ_t` on `SM`. -/
  flow : ℝ → SM → SM
  /-- Busemann displacement `β` and its geodesic derivative `β_dot`. -/
  beta : SM → ℝ
  betaDot : SM → ℝ
  /-- Energy excess `e_excess > 0` and angular determinant excess `D_X > 0` (non-isometric). -/
  energyExcess : ℝ
  angDetExcess : ℝ
  energyExcess_pos : 0 < energyExcess
  angDetExcess_pos : 0 < angDetExcess
  c_ed : ℝ
  hc_ed : 0 < c_ed
  energy_le_D : energyExcess ≤ c_ed * angDetExcess
  /-- Uniform threshold `b > 0` and two-cap constant `c_cap > 0` (depending only on `n, k`). -/
  b : ℝ
  c_cap : ℝ
  hb_pos : 0 < b
  hc_cap_pos : 0 < c_cap
  /-- Two-cap estimate from `trajectoryflux`: for either sign `σ ∈ {-1, 1}`, the set of pairs
  `(v, w)` with `σ β(v) ≥ b` and `σ β(w) ≤ -b` has `ζ`-measure at least `2 c_cap D_X`. -/
  two_cap_meas : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    MeasurableSet {vw : SM × SM | b ≤ σ * beta vw.1 ∧ σ * beta vw.2 ≤ -b}
  two_cap_mass : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    ENNReal.ofReal (2 * c_cap * angDetExcess) ≤
      ζ {vw : SM × SM | b ≤ σ * beta vw.1 ∧ σ * beta vw.2 ≤ -b}
  /-- Measurability of the exit event for any `0 < a < b`, `H > 0`, `σ = ±1`. -/
  exit_event_meas : ∀ (σ a H : ℝ), (σ = 1 ∨ σ = -1) → 0 < a → a < b → 0 < H →
    MeasurableSet {v : SM | b ≤ σ * beta v ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ σ * beta (flow t v) < a}
  /-- Measurability of `beta : SM → ℝ` (needed to split Borel level sets `J` into positive and
  negative halves). -/
  beta_measurable : Measurable beta
  /-- Supply of a `ConfinedExitSetting` for the piecewise-linear ramp `exitRamp a (σ * beta ·)`
  on `(SM, ζ, flow)` with `p ≤ C_nbhd * D_X` (from `trajectoryflux` and [NS]). Theorem V invokes
  Theorem VI(2) (`theorem_VI_part2_confined_exit`) directly on this `ConfinedExitSetting` rather
  than assuming its bound. -/
  ramp_confined : ∀ (σ a : ℝ), (σ = 1 ∨ σ = -1) → 0 < a → a < b →
    ∃ (C_nbhd : ℝ) (cfg : ConfinedExitSetting),
      0 ≤ C_nbhd ∧
      cfg.p ≤ C_nbhd * angDetExcess ∧
      (∀ H : ℝ, 1 ≤ H →
        ζ {vw : SM × SM |
            (∀ t : ℝ, 0 ≤ t → t ≤ H → exitRamp a (σ * beta (flow t vw.1)) = 1) ∧
            exitRamp a (σ * beta vw.2) = 0} ≤
          cfg.ζ {vw : cfg.SM × cfg.SM |
            (∀ t : ℝ, 0 ≤ t → t ≤ H → cfg.g (cfg.flow t vw.1) = 1) ∧ cfg.g vw.2 = 0})
  /-- Coarea / FTC crossing lower bound (`bothvisits`, `trajectoryflux`):
  each trajectory in the exit event crosses the full interval `[a, b]` for `σ β`, so for any
  Borel `J ⊂ [a, b]` (or `[-b, -a]`), the one-sided crossing integral is bounded below by
  `c_coarea(a) * μ(exit_event) * volume(J)`, and the two signed flux measures coincide. -/
  coareaConst : ℝ → ℝ
  coareaConst_pos : ∀ a : ℝ, 0 < a → a < b → 0 < coareaConst a
  one_sided_flux_eq : ∀ (J : Set ℝ), MeasurableSet J →
    (∫ v in {v : SM | beta v ∈ J}, posPart (betaDot v) ∂μ) =
    (∫ v in {v : SM | beta v ∈ J}, posPart (-betaDot v) ∂μ)
  flux_integrable : ∀ (σ : ℝ) (J : Set ℝ), (σ = 1 ∨ σ = -1) → MeasurableSet J →
    IntegrableOn (fun v => posPart (σ * betaDot v)) {v : SM | beta v ∈ J} μ
  flux_ge_of_exit : ∀ (σ a H : ℝ) (J : Set ℝ),
    (σ = 1 ∨ σ = -1) → 0 < a → a < b → 0 < H →
    MeasurableSet J → (∀ s ∈ J, a ≤ σ * s ∧ σ * s ≤ b) →
    coareaConst a *
        (μ {v : SM | b ≤ σ * beta v ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ H ∧ σ * beta (flow t v) < a}).toReal *
        (volume J).toReal ≤
      ∫ v in {v : SM | beta v ∈ J}, posPart (-σ * betaDot v) ∂μ


/-! ## The nine compared headline theorem statements (Main Theorems I–VI) -/

/-- **Theorem I (`main:one` / first part of Theorem `nonshort`)**:
Let `g : X → Y` be a continuous equivariant map between the universal covers of two closed
negatively curved manifolds with equal marked length spectra. Under `NonShorteningSetting`,
`g` is an isometry and the marking is isometric. -/
theorem theorem_I_nonshortening_isometry (S : NonShorteningSetting) :
    letI := S.distX
    letI := S.distY
    Isometry S.g ∧ S.IsIsometricMarking := by sorry

/-- **Theorem II(1) (`main:mean`(1) / Theorems `fixedchord` and `chordexistence`)**:
There exist constants `c_lo, c_hi > 0` depending only on the geometric constants of
`MeanChordSetting` (independent of `t`) such that for every `t > 0`, the infimum
`inf_g ∫_{SM} d_Y(g x, g x_t) dμ` over integrable competitors is attained by a minimizer `g₀`,
satisfies `c_lo * min t 1 * e_excess ≤ (inf_g ∫ d_t dμ) - t ≤ c_hi * min t 1 * e_excess`,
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
      (S.IsIsometric ↔ ∀ t : ℝ, 0 < t → infChord t = t) := by sorry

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
            ∫ x, (Phi (S.distToHarmonic g x) + Phi (S.diffErr g x)) ∂S.ν) := by sorry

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
        (∀ x : S.X, S.diffErrAt t x ≤ C * t ^ 2 * Real.log (1 / t)) := by sorry

/-- **Theorem IV (`main:loops` / Theorem `regularloops`)**:
Given a coordinate box `B × [-b, b]` with a transverse reference `h_ref` (`RegularLoopsSetting`),
there exist uniform constants `c, W, T₀ > 0` such that for every `T ≥ T₀` and every nontrivial
conjugacy class `K`, there exists a representative `γ ∈ K` such that for EVERY positive power
`γ^i` (`i ≥ 1`) simultaneously:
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
                (S.lenY (S.elemPow γ i) x s - S.lenX (S.elemPow γ i) x s = 0 ↔ s = φ x))) := by sorry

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
              ∃ t : ℝ, 0 ≤ t ∧ t ≤ H_a ∧ σ * S.beta (S.flow t v) < a}).toReal := by sorry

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
              ∫ v in {v : S.SM | S.beta v ∈ J}, posPart (σ * S.betaDot v) ∂S.μ := by sorry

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
      (∀ y y' : S.Y, dist (f y) (f y') < S.t * (1 + (⌊dist y y' / S.s⌋ : ℝ))) := by sorry

/-- **Theorem VI(2) (`main:tools`(2) / Theorem `confinedexit`)**:
There exists a constant `C > 0` depending only on the geometric/Hölder parameters in
`ConfinedExitSetting` (independent of `H` and `p`) such that for every `H ≥ 1`,
`Pr(g(φ_t v) = 1 for all t ∈ [0, H] and g(w) = 0) ≤ C * p / log(2 + log(1 + H / (1 + log M₀)))`. -/
theorem theorem_VI_part2_confined_exit (S : ConfinedExitSetting) :
    letI := S.measSM
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      (S.ζ {vw : S.SM × S.SM |
        (∀ t : ℝ, 0 ≤ t → t ≤ H → S.g (S.flow t vw.1) = 1) ∧ S.g vw.2 = 0}).toReal ≤
        C * S.p / doubleLogDenom H S.M₀ := by sorry

end MarkedLengthMaps
