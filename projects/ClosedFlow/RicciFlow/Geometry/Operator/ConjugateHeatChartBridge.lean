/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Geometry.Measure.ChartMass

/-!
# Classical conjugate heat solutions in reflected Euclidean chart cylinders

The uniform chart estimates for the conjugate heat equation
(`exists_uniform_adjoint_chart_scalar_bound`, `exists_uniform_adjoint_chart_mixed_jet_bound`)
are stated for a function `u` on a closed Euclidean cylinder `[c, d] × W` in **reflected time**
`t = -τ`, solving the chart equation `cylinderOperator … u = potential · u` of the reflected metric
family `s ↦ g(-s)` with potential `volumeRateWithin g a b (-s)`. This file transfers a classical
solution `v` of the conjugate heat equation (`IsConjugateHeatOn g c' d' v`, the equation
`-∂_τ v = Δ_{g_τ} v + ½ tr_{g_τ}(∂_τ g_τ) v`) to that form, on any window `[τ₀, τ₂]` strictly
inside `(c', d')` and strictly inside `(a, b)`:

- `contDiffOn_reflectedChart_of_isConjugateHeatOn`: joint smoothness of the reflected Euclidean
  chart representation on `[-τ₂, -τ₀] × W`, `W` the Euclidean chart target;
- `cylinder_equation_reflectedChart_of_isConjugateHeatOn`: the reflected chart equation on
  `[-τ₂, -τ₀] × W`, using the cylinder bridge `cylinder_equation_of_intrinsic_heat_equation` and
  `volumeRateWithin_eq_half_traceTimeDerivMetric`;
- `lintegral_reflectedChart_mul_chartDensity_le`: the weighted Euclidean slice mass on a coordinate
  ball is bounded by the Riemannian mass `∫ v_τ dg_τ`.
-/

open Set Filter MeasureTheory Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The reflected Euclidean chart representation** `(t, y) ↦ v(-t, c⁻¹(y))` of a time-dependent
function `v` on `M`, with `c` the Euclidean chart of `M` at `p`
(`parabolicEuclideanChartRepresentation` of `(t, x) ↦ v(-t, x)`). -/
def reflectedChart (p : M) (v : ℝ → M → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  parabolicEuclideanChartRepresentation I p fun t x => v (-t) x

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- Unfolding the reflected Euclidean chart representation. -/
theorem reflectedChart_apply (p : M) (v : ℝ → M → ℝ) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    reflectedChart (I := I) p v t y =
      v (-t) ((extChartAt I p).symm ((toEuclidean (E := E)).symm y)) :=
  rfl

omit [I.Boundaryless] in
/-- **Joint smoothness in reflected chart coordinates.** A classical conjugate heat solution on
`[c', d']` has a reflected Euclidean chart representation that is `C^∞` on `[-τ₂, -τ₀] × W` for
any window `[τ₀, τ₂] ⊆ (c', d')`, `W` the Euclidean chart target. -/
theorem contDiffOn_reflectedChart_of_isConjugateHeatOn {g : ℝ → SmoothRiemannianMetric I M}
    {c' d' τ₀ τ₂ : ℝ} {v : ℝ → M → ℝ} (hv : IsConjugateHeatOn g c' d' v) (hc : c' < τ₀)
    (hd : τ₂ < d') (p : M) :
    ContDiffOn ℝ ∞ (Function.uncurry (reflectedChart (I := I) p v))
      (Icc (-τ₂) (-τ₀) ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  apply contDiffOn_parabolicEuclideanChartRepresentation
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => -q.1) :=
    contDiff_neg.contMDiff.comp contMDiff_fst
  have hneg : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => ((-q.1 : ℝ), q.2)) :=
    h1.prodMk contMDiff_snd
  refine hv.jointSmooth.comp hneg.contMDiffOn ?_
  rintro ⟨t, x⟩ ⟨ht, -⟩
  exact ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, mem_univ _⟩

/-- **The reflected chart equation.** Let `v` be a classical conjugate heat solution on `[c', d']`
for the metric family `g`, and `[τ₀, τ₂]` a window inside `(c', d')` and inside `(a, b)`. At every
reflected time `t ∈ [-τ₂, -τ₀]` and every point `y` of the Euclidean chart target, the reflected
Euclidean chart representation solves the cylinder equation of the reflected family `s ↦ g(-s)`
with potential `volumeRateWithin g a b (-s)`. -/
theorem cylinder_equation_reflectedChart_of_isConjugateHeatOn [T2Space M]
    {g : ℝ → SmoothRiemannianMetric I M} {a b c' d' τ₀ τ₂ : ℝ} {v : ℝ → M → ℝ}
    (hv : IsConjugateHeatOn g c' d' v) (hc : c' < τ₀) (hd : τ₂ < d') (ha : a < τ₀)
    (hb : τ₂ < b) (h02 : τ₀ < τ₂) (p : M) {t : ℝ} (ht : t ∈ Icc (-τ₂) (-τ₀))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : (toEuclidean (E := E)).symm y ∈ (extChartAt I p).target) :
    cylinderOperator (-τ₂) (-τ₀) (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (fun t y => Matrix.of (fun i j =>
        parabolicChartPrincipalCoefficient (fun s => g (-s)) p i j (parabolicPoint t y)))
      (fun t y => ∑ i, parabolicChartDriftCoefficient (fun s => g (-s)) p i
        (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (reflectedChart (I := I) p v) t y =
      parabolicChartPotentialCoefficient (I := I)
        (fun s x => volumeRateWithin g a b (-s) x) p (parabolicPoint t y) *
        reflectedChart (I := I) p v t y := by
  have htc : -t ∈ Ioo c' d' := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have htab : -t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set z := euclideanChartPoint (I := I) p (parabolicPoint t y) with hz
  have hsl : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v (-t)) :=
    hv.sliceSmooth (-t) (Ioo_subset_Icc_self htc)
  have hderiv : HasDerivAt (fun r => v (-r) z)
      (laplacian (LeviCivita (g (-t))) (g (-t)) (v (-t)) z +
        volumeRateWithin g a b (-t) z * v (-t) z) t := by
    have h1 := hv.equation (-t) htc z
    have h2 : HasDerivAt (fun r => v (-r) z)
        ((-sliceLaplacian g (-t) (v (-t)) z -
          (1 / 2) * traceTimeDerivMetric I g (-t) z * v (-t) z) * -1) t :=
      h1.comp t (hasDerivAt_neg t)
    refine h2.congr_deriv ?_
    rw [volumeRateWithin_eq_half_traceTimeDerivMetric g htab z, sliceLaplacian]
    ring
  exact cylinder_equation_of_intrinsic_heat_equation (-τ₂) (-τ₀) (fun s => g (-s))
    (fun s x => volumeRateWithin g a b (-s) x) p (fun t x => v (-t) x) (parabolicPoint t y)
    hsl hy ((uniqueDiffOn_Icc (by linarith)) t ht) hderiv.hasDerivWithinAt

variable [T2Space M] [SigmaCompactSpace M]

attribute [local instance] borelOf

omit [I.Boundaryless] in
/-- **Weighted Euclidean slice mass in reflected chart coordinates.** On a coordinate ball inside a
compact coordinate set of the chart, the weighted Euclidean mass of the reflected chart
representation at reflected time `t` is at most the Riemannian mass `∫ v_{-t} dg_{-t}`. -/
theorem lintegral_reflectedChart_mul_chartDensity_le (g : ℝ → SmoothRiemannianMetric I M)
    (p : M) {v : ℝ → M → ℝ} (t : ℝ) (hv : Continuous (v (-t)))
    (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) {R : ℝ}
    (hball : closedBall x₀ R ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    (∫⁻ y in ball x₀ R, ENNReal.ofReal
      (reflectedChart (I := I) p v t y *
        chartDensityOnE (g (-t)) p ((toEuclidean (E := E)).symm y))) ≤
      ∫⁻ x, ENNReal.ofReal (v (-t) x) ∂riemannianVolumeMeasure I M (g (-t)) := by
  have := borelSpace_borelOf M
  have hKt : (toEuclidean (E := E)) ⁻¹' closedBall x₀ R ⊆ (extChartAt I p).target := by
    intro y hy
    have hh := hball hy
    change (toEuclidean (E := E)).symm ((toEuclidean (E := E)) y) ∈
      (extChartAt I p).target at hh
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh
  exact RicciFlow.Geometry.Measure.lintegral_euclidean_chartDensity_le (g (-t)) p
    (isCompact_closedBall x₀ R) hKt ball_subset_closedBall (v (-t)) hv.measurable

end RicciFlow.Geometry.Operator

end
