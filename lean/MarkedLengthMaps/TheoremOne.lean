-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import MarkedLengthMaps.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem I (`main:one` / `nonshort`)

Proves:
1. `pair_counting_mod_two`: mod-2 pair counting on an odd finite regular fiber with a symmetric
   reflexive relation and constant row parity forces the local degree `b = 1` in `ZMod 2`.
2. `offset_monotone_step`: closed ball covering + 1-Lipschitz Busemann cocycle yields
   `U(ψ_t w) ≥ U(w)`.
3. `ae_eq_of_le_comp_measurePreserving`: for any measure-preserving map `T` and integrable `f`
   with `f ≤ f ∘ T`, one has `f ∘ T = f` almost everywhere.
4. `reversal_forces_zero_shift`: constant `U ≡ C` together with Busemann reversal nonnegativity
   and geodesic line minimization forces `C = 0`.
5. `theorem_I_nonshortening_isometry`: Theorem I (`main:one`) of the paper.
-/

@[expose] public section

open MeasureTheory Set Filter Finset

namespace MarkedLengthMaps

/-- Mod-2 pair-counting lemma (`nonshort`, "Covering a ball by counting pairs"):
if `K` is a finite type of odd cardinality equipped with a reflexive symmetric relation `R`
whose rows all have parity `b : ZMod 2`, then `b = 1`. Off-diagonal pairs cancel in reverse
order via `Prod.swap`, leaving the odd diagonal. -/
theorem pair_counting_mod_two {K : Type*} [Fintype K] [DecidableEq K]
    (hodd : Odd (Fintype.card K))
    (R : K → K → Prop) [DecidableRel R]
    (hR_refl : ∀ a : K, R a a)
    (hR_symm : ∀ a b : K, R a b → R b a)
    (b : ZMod 2)
    (hrow : ∀ a : K, (((Finset.univ.filter fun a' : K => R a a').card : ℕ) : ZMod 2) = b) :
    b = 1 := by
  let S : Finset (K × K) := Finset.univ.filter fun p => R p.1 p.2
  have hodd_zmod : ((Fintype.card K : ℕ) : ZMod 2) = 1 := by
    obtain ⟨m, hm⟩ := hodd
    rw [hm]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2]
    ring
  -- Count S by rows: (S.card : ZMod 2) = (|K| : ZMod 2) * b = b.
  have hrows : ((S.card : ℕ) : ZMod 2) = b := by
    have hcard : S.card = ∑ a : K, (Finset.univ.filter fun a' : K => R a a').card := by
      have h1 : S.card = ∑ p : K × K, if R p.1 p.2 then 1 else 0 := by
        dsimp only [S]
        rw [Finset.card_filter]
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.card_filter]
    rw [hcard, Nat.cast_sum]
    have hsum : (∑ a : K, ((Finset.univ.filter fun a' : K => R a a').card : ZMod 2)) =
        ∑ _a : K, b := Finset.sum_congr rfl fun a _ => hrow a
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hodd_zmod, one_mul]
  -- Split S into diagonal (cardinality |K|) and off-diagonal (paired by Prod.swap, sum 0 mod 2).
  let Sdiag : Finset (K × K) := S.filter fun p => p.1 = p.2
  let Soff : Finset (K × K) := S.filter fun p => p.1 ≠ p.2
  have hsplit : S.card = Sdiag.card + Soff.card := by
    have hunion : Sdiag ∪ Soff = S := by
      ext p; simp only [Sdiag, Soff, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Sdiag Soff := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hdiag : Sdiag.card = Fintype.card K := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hEq
      have h1 : p₁.1 = p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 = p₂.2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext hEq (h1.symm.trans (hEq.trans h2))
    · intro a _
      refine ⟨(a, a), ?_, rfl⟩
      simp [Sdiag, S, hR_refl a]
  have hoff : ((Soff.card : ℕ) : ZMod 2) = 0 := by
    have hsum_eq : ((Soff.card : ℕ) : ZMod 2) = ∑ _p ∈ Soff, (1 : ZMod 2) := by
      simp
    rw [hsum_eq]
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro _ _; rfl
    · intro p hp _
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      intro hswap
      exact hne (congrArg Prod.fst hswap).symm
    · intro p hp
      obtain ⟨hpS, hne⟩ := Finset.mem_filter.mp hp
      have hR : R p.1 p.2 := (Finset.mem_filter.mp hpS).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_symm p.1 p.2 hR⟩, hne.symm⟩
    · intro p _; exact Prod.swap_swap p
  have htot : ((S.card : ℕ) : ZMod 2) = 1 := by
    rw [hsplit, Nat.cast_add, hdiag, hodd_zmod, hoff, add_zero]
  exact hrows.symm.trans htot

/-- From closed ball covering at distance `t` and the 1-Lipschitz Busemann cocycle, the maximum
preimage Busemann offset `U` is nondecreasing along the time-`t` geodesic flow:
`U(w) ≤ U(ψ_t w)`. -/
theorem offset_monotone_step (S : NonShorteningSetting) (hdeg : S.localDegree = 1) (wbar : S.SN) :
    S.maxOffset wbar ≤ S.maxOffset (S.flowN S.t wbar) := by
  let _ := S.distX
  let _ := S.distY
  obtain ⟨w, rfl⟩ := S.quotY_surj wbar
  obtain ⟨z, hgz, hbz⟩ := S.maxOffset_attained w
  have hdist : dist (S.g z) (S.projY (S.flowY S.t w)) ≤ S.t := by
    rw [hgz, S.dist_proj_flowY S.t w S.ht_pos.le]
  obtain ⟨z', hzz', hgz'⟩ := S.ball_covering_of_deg_one hdeg z (S.projY (S.flowY S.t w)) hdist
  have hcoc := S.busemann_cocycle S.t w z z' S.ht_pos.le
  have hge := S.maxOffset_ge (S.flowY S.t w) z' hgz'
  rw [S.quotY_flow S.t w] at hge
  linarith

/-- Ergodic monotonicity rigidity: if `T` preserves `μ`, `f` is `μ`-integrable, and
`f x ≤ f (T x)` for every `x`, then `f (T x) = f x` for `μ`-almost every `x`. -/
theorem ae_eq_of_le_comp_measurePreserving {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : α → α} (hT : MeasurePreserving T μ μ) {f : α → ℝ} (hf : Integrable f μ)
    (hle : ∀ x, f x ≤ f (T x)) :
    ∀ᵐ x ∂μ, f (T x) = f x := by
  have hfT : Integrable (fun x => f (T x)) μ := by
    have hfm : Integrable f (Measure.map T μ) := by rwa [hT.map_eq]
    exact (integrable_map_measure hfm.aestronglyMeasurable hT.measurable.aemeasurable).mp hfm
  have hdiff : Integrable (fun x => f (T x) - f x) μ := hfT.sub hf
  have hnn : 0 ≤ᵐ[μ] fun x => f (T x) - f x :=
    Eventually.of_forall fun x => sub_nonneg.mpr (hle x)
  have hint_comp : ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
    have hmap : ∫ y, f y ∂(Measure.map T μ) = ∫ x, f (T x) ∂μ :=
      integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hf.aestronglyMeasurable)
    rw [← hmap, hT.map_eq]
  have hint_zero : ∫ x, (f (T x) - f x) ∂μ = 0 := by
    rw [integral_sub hfT hf, hint_comp, sub_self]
  have hzero_ae : (fun x => f (T x) - f x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hdiff).mp hint_zero
  filter_upwards [hzero_ae] with x hx
  exact sub_eq_zero.mp hx

/-- Reversal symmetry forces the constant offset `C` to be `0`: Busemann nonnegativity gives
`0 ≤ C`, and substituting `v` and `-v` into `g (projX v) = projY (flowY C (conj v))` gives
`2 * C = 0`. -/
theorem reversal_forces_zero_shift (S : NonShorteningSetting) {C : ℝ}
    (hconst : ∀ w : S.SN, S.maxOffset w = C) (hSX : Nonempty S.SX) :
    C = 0 := by
  let _ := S.distX
  let _ := S.distY
  let _ := S.measSN
  let _ := S.probN
  obtain ⟨v₀⟩ := hSX
  -- First show 0 ≤ C via opposite-end Busemann nonnegativity at w₀ = conj v₀.
  have hC_nonneg : 0 ≤ C := by
    let w₀ := S.conj v₀
    obtain ⟨z, hgz, hbz⟩ := S.maxOffset_attained w₀
    have hrev_le : S.busemannOffset (S.revY w₀) z ≤ S.maxOffset (S.quotY (S.revY w₀)) := by
      have h0 : dist (S.projY (S.flowY 0 w₀)) (S.projY (S.flowY 0 (S.revY w₀))) = 2 * 0 :=
        S.dist_shift_rev 0 w₀ le_rfl
      simp only [S.flowY_zero, mul_zero, dist_eq_zero] at h0
      exact S.maxOffset_ge (S.revY w₀) z (hgz.trans h0)
    have hsum := S.busemann_rev_nonneg w₀ z
    rw [hconst (S.quotY w₀)] at hbz
    rw [hconst (S.quotY (S.revY w₀))] at hrev_le
    linarith
  -- Now substitute v₀ and revX v₀ into the shift formula.
  have h1 := S.shift_formula_of_const_offset C hC_nonneg hconst v₀
  have h2 := S.shift_formula_of_const_offset C hC_nonneg hconst (S.revX v₀)
  rw [S.projX_rev, S.conj_rev] at h2
  have heq : S.projY (S.flowY C (S.conj v₀)) = S.projY (S.flowY C (S.revY (S.conj v₀))) :=
    h1.symm.trans h2
  have h2C : 2 * C = 0 := by
    have hd := S.dist_shift_rev C (S.conj v₀) hC_nonneg
    rw [heq, dist_self] at hd
    exact hd.symm
  linarith

/-- **Theorem I (`main:one` / first part of Theorem `nonshort`)**:
Let `g : X → Y` be a continuous equivariant map between the universal covers of two closed
negatively curved manifolds with equal marked length spectra. If for one number `t > 0`,
`d_X(x, y) = t → d_Y(g x, g y) ≥ t`, then `g` is an isometry and the marking is isometric. -/
theorem theorem_I_nonshortening_isometry (S : NonShorteningSetting) :
    letI := S.distX
    letI := S.distY
    Isometry S.g ∧ S.IsIsometricMarking := by
  let _ := S.distX
  let _ := S.distY
  let _ := S.measSN
  let _ := S.probN
  let _ := S.regFintype
  let _ := S.regDecEq
  -- Step 1: Mod-2 pair counting forces localDegree = 1.
  have hdeg : S.localDegree = 1 := by
    refine pair_counting_mod_two S.regFiber_odd
      (fun a a' => dist (S.regPoints a) (S.regPoints a') < S.t) ?_ ?_ S.localDegree S.row_parity
    · intro a
      rw [dist_self]
      exact S.ht_pos
    · intro a b hab
      rwa [dist_comm]
  -- Step 2: Closed ball covering + Busemann cocycle gives U(wbar) ≤ U(ψ̄_t wbar).
  have hmono : ∀ wbar : S.SN, S.maxOffset wbar ≤ S.maxOffset (S.flowN S.t wbar) :=
    offset_monotone_step S hdeg
  -- Step 3: Flow invariance of μN gives U(ψ̄_t wbar) = U(wbar) μN-a.e.
  have hae : ∀ᵐ wbar ∂S.μN, S.maxOffset (S.flowN S.t wbar) = S.maxOffset wbar :=
    ae_eq_of_le_comp_measurePreserving (S.flowN_mp S.t) S.maxOffset_integrable hmono
  -- Step 4: Continuity / ergodicity makes U identically equal to a constant C.
  obtain ⟨C, hconst⟩ := S.const_of_ae_flow_inv hae
  -- Step 5: Prove Isometry S.g (handling empty X vacuously and nonempty X via C = 0).
  have hiso : Isometry S.g := by
    rw [isometry_iff_dist_eq]
    intro x x'
    obtain ⟨v, hvx, hvx'⟩ := S.geodesic_join x x'
    have hC : C = 0 := reversal_forces_zero_shift S hconst ⟨v⟩
    have hconst0 : ∀ wbar : S.SN, S.maxOffset wbar = 0 := fun wbar => (hconst wbar).trans hC
    have hgv : S.g (S.projX v) = S.projY (S.conj v) := by
      have hf := S.shift_formula_of_const_offset 0 le_rfl hconst0 v
      rwa [S.flowY_zero] at hf
    have hgv' : S.g (S.projX (S.flowX (dist x x') v)) =
        S.projY (S.flowY (dist x x') (S.conj v)) := by
      have hf := S.shift_formula_of_const_offset 0 le_rfl hconst0 (S.flowX (dist x x') v)
      rw [S.flowY_zero, S.conj_flow] at hf
      exact hf
    conv_lhs => rw [← hvx, ← hvx', hgv, hgv']
    exact S.dist_proj_flowY (dist x x') (S.conj v) dist_nonneg
  exact ⟨hiso, S.isometric_of_isometry hiso⟩

end MarkedLengthMaps
