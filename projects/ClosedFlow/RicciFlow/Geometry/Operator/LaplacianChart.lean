/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Geometry.Operator.Laplacian.ChartAdjoint
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification

/-!
# The canonical Laplacian in nondivergence chart form

For a globally smooth scalar, the canonical Levi-Civita Laplacian is its chart
Hessian contracted with the actual inverse Gram matrix minus the contracted
Christoffel drift applied to its chart derivative. The chart is arbitrary among
those containing the evaluation point; it need not be centered at that point.

The proof expands the actual Voss-Weyl flux and uses the actual contracted
Christoffel law. No positive-dimension, completeness or curvature hypothesis is used.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open scoped ContDiff Manifold Topology
namespace RicciFlow.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual Laplacian equals its principal second-order chart part minus
the actual contracted Christoffel first-order term. -/
theorem laplacian_eq_chart_nondivergence
    (g : SmoothRiemannianMetric I M) (a : M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {y : E} (hy : y ∈ (extChartAt I a).target) :
    laplacian (LeviCivita g) g f ((extChartAt I a).symm y) =
      (∑ i, ∑ j, chartInvGramOnE g a i j y *
        fderiv ℝ (fderiv ℝ (scalarOnE (I := I) a f)) y
          (chartModelBasis E i) (chartModelBasis E j)) -
      (∑ k, (∑ i, ∑ j, chartInvGramOnE g a i j y * chartChristoffel g a i j k y) *
        fderiv ℝ (scalarOnE (I := I) a f) y (chartModelBasis E k)) := by
  classical
  let φ := scalarOnE (I := I) a f
  let ρ := chartDensityOnE g a
  let A := chartInvGramOnE g a
  let beta := fun k => ∑ i, ∑ j, A i j y * chartChristoffel g a i j k y
  have hφ : ContDiffAt ℝ 2 φ y :=
    ((scalarOnE_contDiffOn a hf).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hy)).of_le
      (by simp)
  have hρ : 0 < ρ y := chartDensity_pos g a
    (extChartAt_symm_mem_trivializationAt_baseSet a hy)
  have hflux (i : Fin (Module.finrank ℝ E)) : chartVossWeylIntegrand g a f i =
      fun z => ∑ j, (ρ z * A i j z) * partialDeriv j φ z := by
    funext z
    simp only [chartVossWeylIntegrand, gradChartCoeffOnE, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [ρ, A, φ]
    ring
  have hdiv (j : Fin (Module.finrank ℝ E)) :
      (∑ i, partialDeriv i (fun z => ρ z * A i j z) y) = -ρ y * beta j := by
    have h := chartContractedChristoffel_holds_of_boundaryless g a hy j
    change beta j = -(1 / ρ y) *
      ∑ i, partialDeriv i (fun z => ρ z * A j i z) y at h
    have hc (i : Fin (Module.finrank ℝ E)) :
        (fun z => ρ z * A j i z) = (fun z => ρ z * A i j z) := by
      funext z
      rw [show A j i z = A i j z from chartInvGramOnE_symm g a j i z]
    simp_rw [hc] at h
    field_simp [hρ.ne'] at h
    nlinarith only [h]
  have hgrad : (∑ i, ∑ j,
      partialDeriv i (fun z => ρ z * A i j z) y * partialDeriv j φ y) =
      -ρ y * ∑ j, beta j * partialDeriv j φ y := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hdiv]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hs := sum_partialDeriv_chartDensity_invGram_mul_partialDeriv g a hy hφ
  simp only [Fintype.sum_prod_type, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  rw [laplacian_levi_eq g hf, voss_weyl_laplacian_formula_pointwise g a hf
    (by simpa only [extChartAt_source] using (extChartAt I a).map_target hy)]
  unfold chartVossWeylLaplacian
  rw [(extChartAt I a).right_inv hy]
  simp_rw [hflux]
  change (∑ i, partialDeriv i (fun z => ∑ j, (ρ z * A i j z) * partialDeriv j φ z) y) / ρ y = _
  apply (div_eq_iff hρ.ne').mpr
  rw [hs]
  simp only [Finset.sum_add_distrib]
  change (∑ i, ∑ j, (ρ y * A i j y) *
      fderiv ℝ (fderiv ℝ φ) y (chartModelBasis E i) (chartModelBasis E j)) +
      (∑ i, ∑ j, partialDeriv i (fun z => ρ z * A i j z) y * partialDeriv j φ y) = _
  rw [hgrad]
  have hp : (∑ i, ∑ j, (ρ y * A i j y) *
      fderiv ℝ (fderiv ℝ φ) y (chartModelBasis E i) (chartModelBasis E j)) =
      ρ y * ∑ i, ∑ j, A i j y *
        fderiv ℝ (fderiv ℝ φ) y (chartModelBasis E i) (chartModelBasis E j) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hp]
  change ρ y * (∑ i, ∑ j, A i j y *
      fderiv ℝ (fderiv ℝ φ) y (chartModelBasis E i) (chartModelBasis E j)) +
      -ρ y * (∑ j, beta j * partialDeriv j φ y) =
    ((∑ i, ∑ j, A i j y *
      fderiv ℝ (fderiv ℝ φ) y (chartModelBasis E i) (chartModelBasis E j)) -
      (∑ j, beta j * partialDeriv j φ y)) * ρ y
  ring

end RicciFlow.Geometry.Operator
