/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Integration.OrthonormalParametricVolume
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import DifferentialGeometry.Geometry.Metric.Euclidean
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens


/-!
# The actual metric-change density on a parametrization source

The invariant ratio of Riemannian volume densities is the ratio of orthonormal
Gram determinants. On an open Euclidean source with the pulled-back metric,
this is exactly the actual parametrization Jacobian.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory TopologicalSpace DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance (U : Opens E) : LocallyCompactSpace U := U.isOpen.locallyCompactSpace

private theorem normalized_chartDensity_self
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M) (b : OrthonormalBasis ι ℝ E) :
    (Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ) *
      chartDensity g x x =
        Real.sqrt (Matrix.of fun i j => g.inner x (b i) (b j)).det := by
  have h := modelHaarScalarFactor_mul_chartDensity g x x b
  rw [TangentBundle.symmL_trivializationAt (mem_chart_source H x),
    mfderivWithin_range_extChartAt_symm] at h
  exact h

/-- The invariant volume ratio is the ratio of the metric Gram determinants
in any orthonormal model basis at the point. -/
theorem riemannianVolumeDensity_eq_orthonormal_gram_ratio
    [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q h : SmoothRiemannianMetric I M) (x : M) (b : OrthonormalBasis ι ℝ E) :
    riemannianVolumeDensity q h x =
      Real.sqrt (Matrix.of fun i j => h.inner x (b i) (b j)).det /
        Real.sqrt (Matrix.of fun i j => q.inner x (b i) (b j)).det := by
  rw [riemannianVolumeDensity_apply_of_mem_chart_source q h x (mem_chart_source H x),
    ← normalized_chartDensity_self h x b, ← normalized_chartDensity_self q x b]
  have hc : (Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ) ≠ 0 := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (modelHaar (E := E)) volume).ne'
  exact (mul_div_mul_left _ _ hc).symm

/-- The invariant volume ratio for the actual pullback metric on an open
Euclidean source is exactly the orthonormal parametrization Jacobian. -/
theorem riemannianVolumeDensity_parametric_pullback
    [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (b : OrthonormalBasis ι ℝ E)
    (U : Opens E) (hU : (U : Set E) ⊆ Ψ.source) (z : U) :
    let V : Opens M := ⟨Ψ '' (U : Set E), image_opens_isOpen Ψ hU⟩
    riemannianVolumeDensity ((euclideanMetric (E := E)).restrictOpen U)
      (Diffeomorph.pullbackMetricCross (g.restrictOpen V)
        (PartialDiffeomorph.toOpensDiffeo Ψ hU)) z =
      orthonormalParamDensity g Ψ b z := by
  dsimp only
  rw [riemannianVolumeDensity_eq_orthonormal_gram_ratio _ _ z b]
  have hflat : (Matrix.of fun i j =>
      ((euclideanMetric (E := E)).restrictOpen U).inner z (b i) (b j)) = 1 := by
    ext i j
    change inner ℝ (b i) (b j) = (1 : Matrix ι ι ℝ) i j
    simp only [b.inner_eq_ite, Matrix.one_apply]
  rw [hflat, Matrix.det_one, Real.sqrt_one, div_one]
  congr 2
  ext i j
  change g.inner (Ψ z)
    (mfderiv 𝓘(ℝ, E) I (PartialDiffeomorph.toOpensDiffeo Ψ hU) z
      (show TangentSpace 𝓘(ℝ, E) z from b i))
    (mfderiv 𝓘(ℝ, E) I (PartialDiffeomorph.toOpensDiffeo Ψ hU) z
      (show TangentSpace 𝓘(ℝ, E) z from b j)) =
    g.inner (Ψ z) (mfderiv 𝓘(ℝ, E) I Ψ z (b i))
      (mfderiv 𝓘(ℝ, E) I Ψ z (b j))
  exact congrArg₂ (fun u v => g.inner (Ψ z) u v)
    (PartialDiffeomorph.mfderiv_toOpensDiffeo Ψ hU z (b i))
    (PartialDiffeomorph.mfderiv_toOpensDiffeo Ψ hU z (b j))

end DifferentialGeometry.Integral.Measure
end
