/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.ChartPoissonDirichlet
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalVossWeyl

/-! Exact conversion of the actual chart divergence to the geometric Laplacian. -/
noncomputable section
open MeasureTheory Set Filter Manifold
open scoped ENNReal ContDiff Manifold Topology
namespace DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DeGiorgi DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
/-- The actual Voss--Weyl expression equals divergence of the density-weighted
inverse metric against the Euclidean coordinate gradient. -/
theorem chartVossWeyl_eq_euclidean_flux
    (g : SmoothRiemannianMetric I M) (a : M) (f : M → ℝ)
    {x : M} (hx : x ∈ (extChartAt I a).source) :
    let v : V → ℝ := fun y => f ((extChartAt I a).symm ((toEuclidean (E := E)).symm y))
    let y := toEuclidean (E := E) (extChartAt I a x)
    chartVossWeylLaplacian g a f x =
      (∑ i : Fin (Module.finrank ℝ E), fderiv ℝ
        (fun z => (matMulE (fun j k => weightedInvGramOnEuclid g a j k z)
          (smoothGradField v z)) i) y (EuclideanSpace.single i 1)) /
            densityOnEuclid g a y := by
  dsimp only
  let e := toEuclidean (E := E)
  let v : V → ℝ := fun y => f ((extChartAt I a).symm (e.symm y))
  let flux : V → V := fun y => matMulE
    (fun i j => weightedInvGramOnEuclid g a i j y) (smoothGradField v y)
  have hpartial (z : V) (j : Fin (Module.finrank ℝ E)) :
      partialDeriv (E := E) j (scalarOnE (I := I) a f) (e.symm z) =
        (smoothGradField v z) j := by
    change fderiv ℝ (scalarOnE (I := I) a f) (e.symm z) (chartModelBasis E j) =
      fderiv ℝ ((scalarOnE (I := I) a f) ∘ e.symm) z (EuclideanSpace.single j 1)
    rw [e.symm.comp_right_fderiv, ContinuousLinearMap.comp_apply, chartModelBasis_apply]
    rfl
  have hintegrand (i : Fin (Module.finrank ℝ E)) :
      chartVossWeylIntegrand g a f i = (fun z => flux z i) ∘ e := by
    funext z
    have hp := fun j => hpartial (e z) j
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hp
    simp only [Function.comp_apply, chartVossWeylIntegrand, gradChartCoeffOnE, flux,
      weightedInvGramOnEuclid,
      densityOnEuclid, invGramOnEuclid, v, e, ContinuousLinearEquiv.symm_apply_apply]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hp j]
    change _ * _ * _ = _ * _ * _
    dsimp only [chartInvGramOnE, chartDensityOnE, v, e]
    ring
  unfold chartVossWeylLaplacian
  have hden : densityOnEuclid g a (e (extChartAt I a x)) = chartDensity g a x := by
    simp only [densityOnEuclid, e, ContinuousLinearEquiv.symm_apply_apply,
      (extChartAt I a).left_inv hx]
  rw [← hden]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [partialDeriv, hintegrand i, e.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    chartModelBasis_apply]
  simp only [e, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  rfl
end DifferentialGeometry.Analysis.Laplacian.MetricExtension
