/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryMetricLocalBound
import DifferentialGeometry.Geometry.Operator.Gradient.QuadraticForm
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # The intrinsic calibrated gradient bound in the very same model coordinates -/

noncomputable section
open Set Metric MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private theorem coordinate_partial_equiv (u : E → ℝ) (y : V)
    (i : Fin (Module.finrank ℝ E)) :
    fderiv ℝ (u ∘ (toEuclidean (E := E)).symm) y (EuclideanSpace.single i 1) =
      fderiv ℝ u ((toEuclidean (E := E)).symm y) (chartModelBasis E i) := by
  rw [(toEuclidean (E := E)).symm.comp_right_fderiv (f := u) (x := y),
    ContinuousLinearMap.comp_apply]
  congr 1
  rw [chartModelBasis_apply]
  rfl

/-- Exact intrinsic gradient square for the actual inverse chart and its native
inverse Gram matrix. No norm-equivalence constant is assumed. -/
theorem intrinsic_gradient_square_eq_coordinate_quadratic
    (g : SmoothRiemannianMetric I M) (α : M) {F : M → ℝ} {y : V}
    (hy : y ∈ chartTargetEuclid (I := I) α)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) :
    normGradSqFun g F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        invGramOnEuclid (I := I) g α i j y *
          fderiv ℝ (fun z => F ((extChartAt I α).symm
            ((toEuclidean (E := E)).symm z))) y (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z => F ((extChartAt I α).symm
            ((toEuclidean (E := E)).symm z))) y (EuclideanSpace.single j 1) := by
  let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have ht := toEuclidean_symm_mem_target (I := I) hy
  have hx : x ∈ (chartAt H α).source := by
    simpa only [extChartAt_source_eq_chartAt_source] using (extChartAt I α).map_target ht
  have back : extChartAt I α x = (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv ht
  rw [normGradSqFun_def, grad_norm_sq_eq_chartGradientBilin g α hF hx,
    chartGradientBilin_apply, back]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change chartInvGramMatrix g α x i j *
      fderiv ℝ (scalarOnE (I := I) α F) ((toEuclidean (E := E)).symm y)
        (chartModelBasis E j) *
      fderiv ℝ (scalarOnE (I := I) α F) ((toEuclidean (E := E)).symm y)
        (chartModelBasis E i) =
    chartInvGramMatrix g α x i j *
      fderiv ℝ ((scalarOnE (I := I) α F) ∘ (toEuclidean (E := E)).symm) y
        (EuclideanSpace.single i 1) *
      fderiv ℝ ((scalarOnE (I := I) α F) ∘ (toEuclidean (E := E)).symm) y
        (EuclideanSpace.single j 1)
  rw [coordinate_partial_equiv, coordinate_partial_equiv]
  ring

/-- The original intrinsic potential is uniformly bounded on the regular part using
its actual age-weighted calibration and the same spatial deleted-set tube bound.
No continuity of its assigned values on the deleted set is imposed. -/
theorem exists_metric_regular_potential_bound_of_intrinsic_calibration
    (g : SmoothRiemannianMetric I M) (α : M) {S : Set V} {C δ R τ W : ℝ}
    (hδ : 0 < δ)
    (tube : ∀ r, 0 < r → r < δ → volume (thickening r S) < ⊤ ∧
      volume.real (thickening r S) ≤ C * r ^ 3)
    {c : V} (hR : 0 < R) (hτ : 0 < τ)
    (inside : closedBall c R ⊆ chartTargetEuclid (I := I) α) {F : M → ℝ}
    (hF : ∀ y ∈ ball c R \ S, MDifferentiableAt I 𝓘(ℝ, ℝ) F
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
    (calibration : ∀ y ∈ ball c R \ S,
      τ * normGradSqFun g F
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) ≤
      F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) - W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ ball c R \ S,
      ‖F ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ≤ B := by
  let f : V → ℝ := fun y => F
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
  have regular (y : V) (hy : y ∈ ball c R \ S) : DifferentiableAt ℝ f y := by
    have hyO := inside (ball_subset_closedBall hy.1)
    have hi := (contMDiffOn_chart_symm (I := I) α).contMDiffAt
      ((chartTargetEuclid_isOpen (I := I) α).mem_nhds hyO)
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((hF y hy).comp y (hi.mdifferentiableAt (by simp)))
  refine exists_metric_regular_potential_bound_of_calibration_and_cubic_tubes
    (f := f) (W := W) g α hδ tube hR hτ inside regular ?_
  intro y hy
  rw [← intrinsic_gradient_square_eq_coordinate_quadratic g α
    (inside (ball_subset_closedBall hy.1)) (hF y hy)]
  exact calibration y hy

end RicciFlow.VolumeDichotomy.Closing
