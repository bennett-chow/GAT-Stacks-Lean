/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.NoncompactWeakChartDerivative
import DifferentialGeometry.Analysis.Elliptic.MetricExtension

/-! Exact chart flux for an arbitrary intrinsic vector and a smooth scalar test. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension DeGiorgi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The inverse metric converts covector components of any vector into the
actual density-weighted gradient pairing. -/
theorem chart_gradient_pairing_flux
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {x : M}
    (hx : x ∈ (chartAt H a).source) (w : TangentSpace I x) :
    chartDensity g a x * g.inner x w (gradFun g f x) =
      ∑ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E), chartDensity g a x *
          chartInvGramMatrix (I := I) g a x i j *
            g.inner x w (chartBasisVecFiber (I := I) a j x)) *
              partialDeriv (E := E) i (scalarOnE (I := I) a f) (extChartAt I a x) := by
  have hxb : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [trivializationAt_baseSet_eq_chartAt_source] using hx
  have hxt : extChartAt I a x ∈ interior (extChartAt I a).target := by
    rw [(isOpen_extChartAt_target (I := I) a).interior_eq]
    exact (extChartAt I a).map_source (by simpa only [extChartAt_source] using hx)
  rw [← gradChartLocal_eq_gradFun g a (hf.mdifferentiable (by simp) x) hxb hxt]
  change _ * (g.inner x w) (∑ i, gradChartCoeff g a f i x • chartBasisVecFiber a i x) = _
  rw [map_sum, Finset.mul_sum]
  simp only [map_smul, smul_eq_mul, gradChartCoeff, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [chartInvGramMatrix_symm g a x i j]
  ring

/-- Compact coordinate tests give the Euclidean flux expression pointwise. -/
theorem chart_pullback_pairing_flux [T2Space M]
    (g : SmoothRiemannianMetric I M) (a : M) {ψ : V → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Chart.chartTargetEuclid (I := I) a)
    {y : V} (hy : y ∈ Chart.chartTargetEuclid (I := I) a)
    (G : ∀ x : M, TangentSpace I x) :
    let x := (extChartAt I a).symm ((toEuclidean (E := E)).symm y)
    densityOnEuclid g a y * g.inner x (G x) (gradFun g (Chart.chartPullback I a ψ) x) =
      ∑ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E), weightedInvGramOnEuclid g a i j y *
          Chart.chartPushedRaw I a (fun z => g.inner z (G z) (chartBasisVecFiber a j z)) y) *
            fderiv ℝ ψ y (EuclideanSpace.single i 1) := by
  let z := (toEuclidean (E := E)).symm y
  have hz : z ∈ (extChartAt I a).target := toEuclidean_symm_mem_target hy
  have hx : (extChartAt I a).symm z ∈ (chartAt H a).source := by
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz
  have hf := Chart.chartPullback_contMDiff a hψ hψc hψs
  dsimp only
  change chartDensity g a _ * _ = _
  rw [chart_gradient_pairing_flux g a hf hx]
  apply Finset.sum_congr rfl
  intro i _
  rw [(extChartAt I a).right_inv hz,
    partialDeriv_scalarOnE_chartPullback a hψ i hz]
  simp only [z, ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Chart.chartPushedRaw_apply_of_mem a _ hy]
  rfl
end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
