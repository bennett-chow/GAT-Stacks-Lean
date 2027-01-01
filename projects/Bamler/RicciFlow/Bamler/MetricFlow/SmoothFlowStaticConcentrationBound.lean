/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothFlowStaticConcentration
import RicciFlow.Analysis.Heat.StaticHeatViscosityComparison

/-!
# `H_n`-concentration of the static metric flow of a metric with `Ric ≥ 0`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36,
`H_n`-concentration with `H_n = (n - 1)π²/2 + 4`, static case `g_t ≡ g` with `Ric_g ≥ 0` on a
compact connected boundaryless `n`-manifold.

The source derives the variance bound `Var(ν_{x,t;s}, ν_{y,t;s}) ≤ d(x, y)² + H_n (t - s)` from
the barrier inequality `(Δ_x + Δ_y) d² ≤ H_n` of [7, Theorem 3.5] and a maximum principle on
`M × M`. For a static metric with `Ric ≥ 0` we prove it with the sharp constant `4n ≤ H_n`, one
variable at a time:

- the analytic inputs are in `RicciFlow.Analysis.Heat.StaticHeatViscosityComparison`: the
  **comparison principle** `integral_staticHeatKernel_le_of_viscosity` (if `f` is continuous and
  `Δ f ≤ c` in the viscosity sense at every point, then `∫ f dν_{y,τ;0} ≤ f(y) + c τ` for all
  `τ > 0`) and, with the sharp comparison `Δ d(O, ·)² ≤ 2n`
  (`RicciFlow.Geometry.isLaplacianLEViscosityAt_sqDist`), the bound
  `integral_sqDist_staticHeatKernel_le`: `∫ d(O, ·)² dν_{y,τ} ≤ d(O, y)² + 2nτ`;
- `lintegral_edist_sq_staticHeatKernel_le`: the same bound for the squared distance of the
  slice `RiemannianSlice g`, as a lower integral;
- `metricVariance_staticHeatKernel_le`: applying it in each variable,
  `Var(ν_x^τ, ν_y^τ) ≤ d(x, y)² + 4nτ` for every `τ > 0`. The constant is the Euclidean one:
  in `ℝⁿ`, `Var(N(x, 2τ), N(y, 2τ)) = |x - y|² + 4nτ`.
- `staticVarianceGeneratorBound_four_mul_finrank`: the named contract
  `StaticVarianceGeneratorBound g (4n)` holds, without slack.
- `isHConcentrated_four_mul_finrank` and, since `4n ≤ H_n`, **`isHConcentrated_bamlerHn`**:
  the static metric flow `ricciNonnegStaticMetricFlow g hg J` is `H_n`-concentrated over every
  set of times `J`.
-/

open Set Filter Function MeasureTheory ProbabilityTheory
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Geometry
open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace Bamler.SmoothFlow

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] borelOf

variable (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The squared distance from a point is continuous. -/
private theorem continuous_sqDist (O : M) :
    Continuous fun z : M => (riemannianEDistOf (I := I) g O z).toReal ^ 2 := by
  have h : Continuous fun z : M =>
      dist (RiemannianSlice.ofManifold g O) (RiemannianSlice.ofManifold g z) ^ 2 :=
    (continuous_const.dist (continuous_ofManifold g)).pow 2
  simpa only [RiemannianSlice.dist_ofManifold] using h

include hg in
/-- The one-variable bound for the squared slice distance, as a lower integral. -/
theorem lintegral_edist_sq_staticHeatKernel_le (O y : M) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ b : RiemannianSlice g, edist (RiemannianSlice.ofManifold g O) b ^ 2
        ∂(staticHeatKernel g 0 τ y) ≤
      edist (RiemannianSlice.ofManifold g O) (RiemannianSlice.ofManifold g y) ^ 2 +
        ENNReal.ofReal (2 * Module.finrank ℝ E * τ) := by
  have := borelSpace_borelOf M
  have hpt (b : M) : edist (RiemannianSlice.ofManifold g O) (RiemannianSlice.ofManifold g b) ^ 2 =
      ENNReal.ofReal ((riemannianEDistOf (I := I) g O b).toReal ^ 2) := by
    rw [edist_dist, RiemannianSlice.dist_ofManifold, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
  have hint := integrable_staticHeatKernel_of_continuous g 0 τ (continuous_sqDist g O) y
  calc ∫⁻ b : RiemannianSlice g, edist (RiemannianSlice.ofManifold g O) b ^ 2
        ∂(staticHeatKernel g 0 τ y) =
        ∫⁻ b : M, ENNReal.ofReal ((riemannianEDistOf (I := I) g O b).toReal ^ 2)
          ∂(staticHeatKernel g 0 τ y) := lintegral_congr fun b => hpt b
    _ = ENNReal.ofReal (∫ b, (riemannianEDistOf (I := I) g O b).toReal ^ 2
          ∂(staticHeatKernel g 0 τ y)) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun b => by positivity)).symm
    _ ≤ ENNReal.ofReal ((riemannianEDistOf (I := I) g O y).toReal ^ 2 +
          2 * Module.finrank ℝ E * τ) :=
        ENNReal.ofReal_le_ofReal (integral_sqDist_staticHeatKernel_le g hg O y hτ)
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ← hpt y]

include hg in
/-- **The sharp variance bound.** For a metric with `Ric_g ≥ 0` on a compact connected
boundaryless `n`-manifold and every `τ > 0`, the static conjugate heat-kernel measures satisfy
`Var(ν_x^τ, ν_y^τ) ≤ d_g(x, y)² + 4nτ`. -/
theorem metricVariance_staticHeatKernel_le (x y : M) {τ : ℝ} (hτ : 0 < τ) :
    metricVariance (X := RiemannianSlice g) (staticHeatKernel g 0 τ x)
        (staticHeatKernel g 0 τ y) ≤
      edist (RiemannianSlice.ofManifold g x) (RiemannianSlice.ofManifold g y) ^ 2 +
        ENNReal.ofReal (4 * Module.finrank ℝ E * τ) := by
  have := borelSpace_borelOf M
  set c : ℝ≥0∞ := ENNReal.ofReal (2 * Module.finrank ℝ E * τ) with hc
  have hsplit : ENNReal.ofReal (4 * Module.finrank ℝ E * τ) = c + c := by
    rw [hc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    ring_nf
  set μx : Measure (RiemannianSlice g) := staticHeatKernel g 0 τ x with hμx
  set μy : Measure (RiemannianSlice g) := staticHeatKernel g 0 τ y with hμy
  have : IsProbabilityMeasure μx :=
    (inferInstance : IsProbabilityMeasure (staticHeatKernel g 0 τ x))
  have hx : ∫⁻ a, edist (RiemannianSlice.ofManifold g y) a ^ 2 ∂μx ≤
      edist (RiemannianSlice.ofManifold g y) (RiemannianSlice.ofManifold g x) ^ 2 + c :=
    lintegral_edist_sq_staticHeatKernel_le g hg y x hτ
  calc metricVariance μx μy = ∫⁻ a, ∫⁻ b, edist a b ^ 2 ∂μy ∂μx := rfl
    _ ≤ ∫⁻ a, (edist a (RiemannianSlice.ofManifold g y) ^ 2 + c) ∂μx :=
        lintegral_mono fun a => lintegral_edist_sq_staticHeatKernel_le g hg a y hτ
    _ = ∫⁻ a, edist (RiemannianSlice.ofManifold g y) a ^ 2 ∂μx + c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        congr 1
        exact lintegral_congr fun a => by rw [edist_comm]
    _ ≤ edist (RiemannianSlice.ofManifold g y) (RiemannianSlice.ofManifold g x) ^ 2 + c + c :=
        add_le_add hx le_rfl
    _ = _ := by rw [hsplit, edist_comm, add_assoc]

include hg in
/-- **The short-time contract holds with `H = 4n`.** For a metric with `Ric_g ≥ 0`,
`StaticVarianceGeneratorBound g (4n)` holds (with no slack needed). -/
theorem staticVarianceGeneratorBound_four_mul_finrank :
    StaticVarianceGeneratorBound g (4 * Module.finrank ℝ E) := by
  intro ε hε
  refine ⟨1, one_pos, fun τ hτ _ x y => ?_⟩
  refine (metricVariance_staticHeatKernel_le g hg x y hτ).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
  push_cast
  nlinarith

/-- The short-time contract is monotone in the constant. -/
theorem StaticVarianceGeneratorBound.mono {g : SmoothRiemannianMetric I M} {H H' : ℝ≥0}
    (h : StaticVarianceGeneratorBound g H) (hHH' : H ≤ H') : StaticVarianceGeneratorBound g H' := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h ε hε
  refine ⟨δ, hδ, fun τ hτ hτδ x y => (hb τ hτ hτδ x y).trans
    (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))⟩
  have : (H : ℝ) ≤ H' := hHH'
  nlinarith

/-- **`4n`-concentration.** For a metric with `Ric_g ≥ 0` on a compact connected boundaryless
`n`-manifold, the static metric flow is `4n`-concentrated over every set of times `J`:
`Var(ν_{x,t;s}, ν_{y,t;s}) ≤ d_g(x, y)² + 4n (t - s)`. -/
theorem isHConcentrated_four_mul_finrank (J : Set ℝ) :
    (ricciNonnegStaticMetricFlow g hg J).IsHConcentrated (4 * Module.finrank ℝ E) :=
  isHConcentrated_of_staticVarianceGeneratorBound g hg
    (staticVarianceGeneratorBound_four_mul_finrank g hg) J

/-- `4n ≤ H_n = (n - 1)π²/2 + 4` for every `n ≥ 1`, since `π² ≥ 8`. -/
theorem four_mul_le_bamlerHn {n : ℕ} (hn : 1 ≤ n) : (4 * n : ℝ≥0) ≤ bamlerHn n := by
  rw [← NNReal.coe_le_coe, coe_bamlerHn hn]
  push_cast
  have hpi : (8 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- **Journal Theorem 3.36, `H_n`-concentration, static case.** For a metric with `Ric_g ≥ 0`
on a compact connected boundaryless `n`-manifold, the static metric flow
`ricciNonnegStaticMetricFlow g hg J` is `H_n`-concentrated over every set of times `J`, with
`H_n = (n - 1)π²/2 + 4`. -/
theorem isHConcentrated_bamlerHn (J : Set ℝ) :
    (ricciNonnegStaticMetricFlow g hg J).IsHConcentrated (bamlerHn (Module.finrank ℝ E)) :=
  isHConcentrated_bamlerHn_of_staticVarianceGeneratorBound g hg
    ((staticVarianceGeneratorBound_four_mul_finrank g hg).mono
      (four_mul_le_bamlerHn (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)))) J

end Bamler.SmoothFlow

end
