<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All six main theorems of the paper (encoded as nine compared declarations) are proved given cited theorems from the literature and intermediate geometric and analytic steps of this paper's own proof entered as explicit typed hypotheses (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs check in Lean's kernel. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_marked_length_spectrum_maps/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# A Continuous Equivariant Map That Never Shortens One Distance Is an Isometry, Given Equal Marked Lengths in Negative Curvature

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_marked_length_spectrum_maps).

## Scope and honesty notice

This Lean 4 (`v4.37.1`) formalization covers all six Roman-numeral main theorems of the introduction (Theorems I, II(1), II(2), III, IV, V(1), V(2), VI(1), and VI(2), encoded as nine compared declarations corresponding to eleven of the 141 numbered body results) together with sixteen standalone unconditional supporting theorems and compiled non-vacuous witnesses for all eight setting structures. All nine compared declarations use only Lean's three standard axioms with zero `sorry` and zero custom `axiom` declarations.

Because the full manuscript is a 267-page Riemannian-geometric monograph spanning fifteen parts and 141 numbered body results, this formalization proves the core combinatorial, finite-2-group parity, measure-theoretic, analytic, calculus, and multiscale-iteration deductions of Theorems I–VI in Lean while entering both cited external theorems (Hamenstädt, Eells–Sampson, Hartman, Benoist–Hulin, Wu–Peng, Nica–Špakula, Calderón–Zygmund, Magnus, and the two companion papers) and unformalized intermediate Riemannian/PDE/dynamical estimates of this paper's own body as explicit typed structure fields in `MarkedLengthMaps/Defs.lean`. The remaining 130 numbered internal results of the body are not separately formalized or compared.

For the full file layout, proof architecture, and detailed separation of proved steps vs. cited inputs vs. paper-internal typed hypotheses, see [WHAT_TO_READ.md](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv).

## Main results proved and compared

| Paper result | Lean declaration | What Lean proves inside the theorem (plus standalone library lemmas) | Typed inputs (cited literature and paper-internal intermediate steps) |
| --- | --- | --- | --- |
| Theorem I (`main:one`) | `MarkedLengthMaps.theorem_I_nonshortening_isometry` | Continuous equivariant `g : X -> Y` is an isometry and the marking is isometric: proves mod-2 pair counting forcing `localDegree = 1`, Busemann-offset monotonicity along the flow, ergodic measure-preserving rigidity, reversal forcing `2 C = 0`, and unit-speed geodesic distance preservation. | Cited: 1-Lipschitz Busemann cocycle, opposite-end nonnegativity, reversal-commuting conjugacy. Paper-internal: constant-degree regular-value smooth approximation and ball covering (`row_parity`, `ball_covering_of_deg_one`, `nonshort`), compactness/integrability of `maxOffset` (`nonshort`), continuous/ergodic constancy (`measurableshift`, `finitetimes`), and hinge shift formula (`shift_formula_of_const_offset`, using `[near, (23)-(24)]`). |
| Theorem II(1) (`main:mean` (1)) | `MarkedLengthMaps.theorem_II_part1_mean_chord` | For every `t > 0`, `inf_g int d_Y(g x, g x_t) dmu - t` over integrable competitors is attained and comparable to `min(t, 1) * e_excess`; the marking is isometric iff the infimum equals `t` for one (equivalently every) `t > 0`: proves flow-invariance and reversal-involution chord-Busemann identities, two-sided assembly, and isometric equivalences. | Cited: Liouville flow and reversal invariance, angular determinant excess comparison. Paper-internal: reduction to integrable competitors (`chordDist_integrable`, `busemann_integrable`), symmetrized hinge lower bound (`fixedchord`), Cartan barycentre upper bound (`canonicalmap`), minimizer existence (`chordexistence`), energy-excess equivalence (`harmonicweight`). |
| Theorem II(2) (`main:mean` (2)) | `MarkedLengthMaps.theorem_II_part2_mean_speed` | For every locally Lipschitz equivariant `g : X -> Y`, `int norm(dg(v)) dmu - 1` is comparable to `e_excess + int (Phi(r) + Phi(norm(dg - P dF))) dnu` with `Phi(s) = min(s^2, s)`: proves the quadratic-to-linear `deficit_le_two_Phi` bound and two-sided integral assembly (standalone library lemmas additionally prove `Phi` doubling/subadditivity, `inner_deficit_le_two_Phi` in arbitrary real inner product spaces, and `speed_insertion_pointwise_split`). | Cited: Wu–Peng Busemann mean identity, Calderón–Zygmund singular integral bounds. Paper-internal: fiberwise triangle comparison (`harmonicgap`, `harmonicweight`) and Busemann/Riesz lower bound (`firstpower`, `endpointderivative`). |
| Theorem III (`main:short`) | `MarkedLengthMaps.theorem_III_short_minimizer` | For every `t > 0`, `Q_t` has an a.e.-unique smooth minimizer `j_t`, and for `0 < t <= t_0 < 1`, `sup_X d_Y(j_t, F) <= C t^2` and `sup_X norm(dj_t - P dF) <= C t^2 log(1/t)`: proves a.e. uniqueness from strict CAT(0) midpoint convexity, Young-inequality quadratic bootstrap to `C t^2`, and absorption to `C t^2 log(1/t)`. | Paper-internal: strict CAT(0) midpoint convexity of `Q_t`, existence and smoothness of `j_t` (`chordexistence`, `chordsmooth`), localized cancellation (`uniformposition` (B)), local test estimate and joining expansion (`loggradient` (E)). |
| Theorem IV (`main:loops`) | `MarkedLengthMaps.theorem_IV_regular_loops` | Given a coordinate box `B x [-b, b]` with a transverse reference `h_ref` (`regularzero`), there exist uniform `c, W, T_0 > 0` such that for every `T >= T_0` each nontrivial conjugacy class has `gamma` with `abs(d_X(z, gamma^i z) - l(gamma^i) - 2 T) <= 2 W`, last-coordinate derivative of `d_Y(F z, gamma^i F z) - d_X(z, gamma^i z)` at least `c`, and zero set equal to a unique graph over `B` for all powers `i >= 1`: proves uniform power exponential decay and IVT + MVT unique transverse zero graph (standalone library lemma additionally proves `exists_point_jacobian_ge_one`). | Cited: visual kernel comparison. Paper-internal: existence of the coordinate box and transverse regular zero reference `h_ref` (`regularzero`), representative selection and exponential `C^1` proximity (`regularloops`). |
| Theorem V(1) (`main:cross` (1)) | `MarkedLengthMaps.theorem_V_part1_exit_probability` | For a non-isometric pair, there is `b > 0` and for `0 < a < b` there exist `c_a, H_a > 0` (with `H_a` chosen independently of `e_excess` via `p <= C_nbhd D_X`) such that for `sigma = +-1`, the exit event `{sigma beta >= b and min_{0<=t<=H_a} sigma beta(phi_t v) < a}` has probability at least `c_a * e_excess`: proves piecewise-linear cutoff ramp properties, explicit double-exponential horizon `H_a`, and invokes Theorem VI(2) directly to subtract from the two-cap mass. | Cited: Nica–Špakula visual kernel. Paper-internal: two-cap positive-mass bound (`trajectoryflux`), neighborhood volume bound `p <= C_nbhd D_X` and `ConfinedExitSetting` for the cutoff ramp (`trajectoryflux`), energy-excess equivalence (`harmonicweight`). |
| Theorem V(2) (`main:cross` (2)) | `MarkedLengthMaps.theorem_V_part2_level_crossings` | For each `0 < a < b` there is `c_a > 0` such that for every Borel `J` in `{a <= abs(s) <= b}` and `sigma = +-1`, `int_{beta in J} max(sigma beta_dot, 0) dmu >= c_a * e_excess * abs(J)`: proves disjoint positive/negative split of `J`, sign-symmetry recombination, and additive set-integral lower bound. | Theorem V(1) inputs plus paper-internal one-sided flux symmetry and coarea/FTC crossing lower bound along exiting orbits (`bothvisits`, `trajectoryflux`). |
| Theorem VI(1) (`main:tools` (1)) | `MarkedLengthMaps.theorem_VI_part1_graph_lift` | Continuous proper mod-2 degree-1 `g : X -> Y` with `d_X(x, x') = t -> d_Y(g x, g x') >= s` has a Borel right inverse `f : Y -> X` with `d_Y(y, y') < s -> d_X(f y, f y') < t` and `d_X(f y, f y') < t (1 + floor(d_Y(y, y') / s))`: proves finite 2-group orbit-stabilizer parity yielding `Odd (Nat.card Adm)` for transitive 2-group graphs and geodesic-subdivision floor bound (standalone library lemma additionally proves `char_two_one_add_pow_two_pow`). | Cited: complete nonpositively curved geodesic subdivision, Magnus mod-2 finite 2-group quotient. Paper-internal: homotopy/mod-2 degree invariance of `g^I` on admissible tuples, finite-graph enlargement, and diagonal/Borel cluster extraction inside `borel_of_twoGroup_parity` (`graphlift`). |
| Theorem VI(2) (`main:tools` (2)) | `MarkedLengthMaps.theorem_VI_part2_confined_exit` | For closed `K` in `M` with `p = nu(N_{10}(K))` and `alpha`-Hölder `g : SM -> [0, 1]` supported over `K` with constant `M_0 >= 1`, `Pr(g = 1 on [0, H] and g(w) = 0) <= C p / log(2 + log(1 + H / (1 + log M_0)))`: proves stay-1 probability bound and full backward dyadic iteration + double-sum swap over `i < M <= gamma N / 2` proving the geometric tail directly from `C_0 * s^(gamma/2) <= 1/2` (standalone library lemma additionally proves `telescoping_scale_pigeonhole`). | Cited: interior sampling formula from companion paper. Paper-internal: trivial small-`H` mass bound and multiscale dyadic comparison inequalities (`confinedexit`, `forwardvisit`). |

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`: `leanprover/lean4:v4.37.1`), then run from the `lean/` directory:

```bash
bash scripts/check.sh
```

Expected final output line:

```text
PASS Build, source scan and 9 axiom reports.
```

To run statement comparison with Comparator (including `nanoda` where configured):

```bash
lake --no-cache comparator
```

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
