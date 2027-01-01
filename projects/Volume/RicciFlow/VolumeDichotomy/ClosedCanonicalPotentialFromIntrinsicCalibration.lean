/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalPotentialAcrossTheMetricChart
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryMetricCalibration
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The canonical metric-chart potential from the intrinsic soliton identities -/
noncomputable section
open Set Filter Metric DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Laplacian.MetricExtension MeasureTheory
open scoped Manifold Topology ENNReal ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M] [T2Space M]

/-- On a metric model chart, the original soliton trace and gradient calibration
produce a single smooth extension of the intrinsic potential across the cubic
deletion. The bound on the punctured ball follows from the calibration. -/
theorem canonical_metric_chart_potential_of_intrinsic_calibration
    (g : SmoothRiemannianMetric I M) (α : M) (F : M → ℝ) (c : V) {R δ τ W C : ℝ}
    (positive : 0 < R) (small : 0 < δ) (age : 0 < τ) {S : Set V} (closed : IsClosed S)
    (inside : closedBall c R ⊆ (extChartAt I α).target)
    (tube : ∀ r, 0 < r → r < δ → volume (thickening r S) < ⊤ ∧
      volume.real (thickening r S) ≤ C * r ^ 3)
    (regular : ∀ y ∈ ball c R \ S, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ F ((extChartAt I α).symm y))
    (calib : ∀ y ∈ ball c R \ S, τ * normGradSqFun g F ((extChartAt I α).symm y) ≤
      F ((extChartAt I α).symm y) - W)
    (trace : ∀ y ∈ ball c R \ S, laplacian (LeviCivita g) g F ((extChartAt I α).symm y) =
      4 / (2 * τ) - metricScalarAt g ((extChartAt I α).symm y)) :
    let f := F ∘ (extChartAt I α).symm
    let u := extendFrom (ball c R \ S) f
    ContDiffOn ℝ ∞ u (ball c R) ∧ EqOn u f (ball c R \ S) ∧
      ∀ v : V → ℝ, ContinuousOn v (ball c R) → EqOn v f (ball c R \ S) → EqOn v u (ball c R) := by
  intro f u
  let e := toEuclidean (E := V)
  let v := fun z => F ((extChartAt I α).symm (e.symm z))
  let K := e '' closedBall c R
  have insideK : K ⊆ chartTargetEuclid (I := I) α := image_mono inside
  obtain ⟨A,posA,growth⟩ := Closing.exists_coordinate_growth_constant_of_metric_calibration
    g α ((isCompact_closedBall c R).image e.continuous) insideK age
  have regularF (y : V) (hy : y ∈ ball c R \ S) : ContDiffAt ℝ ∞ f y := by
    have inv := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) α).contMDiffAt
      ((isOpen_extChartAt_target α).mem_nhds (inside (ball_subset_closedBall hy.1)))
    exact contMDiffAt_iff_contDiffAt.mp ((regular y hy).comp y inv)
  have pull (y : V) : fderiv ℝ f y = (fderiv ℝ v (e y)).comp e.toContinuousLinearMap := by
    have eq : v ∘ e = f := funext fun z => by simp only [Function.comp_apply,v,f,e.symm_apply_apply]
    rw [← e.comp_right_fderiv,eq]
  have growRaw (y : V) (hy : y ∈ ball c R \ S) :
      0 ≤ f y - W ∧ ‖fderiv ℝ f y‖ ^ 2 ≤ (A * ‖e.toContinuousLinearMap‖^2) * (f y - W) := by
    have inK : e y ∈ K := mem_image_of_mem _ (ball_subset_closedBall hy.1)
    have md := (regular y hy).mdifferentiableAt (by simp)
    have intrinsic := Closing.intrinsic_gradient_square_eq_coordinate_quadratic g α
      (F := F) (insideK inK) (by simpa only [e,ContinuousLinearEquiv.symm_apply_apply] using md)
    obtain ⟨floor,sq⟩ := growth v W (e y) inK (by
      rw [← intrinsic]
      simpa only [v,e,ContinuousLinearEquiv.symm_apply_apply] using calib y hy)
    simp only [v,e.symm_apply_apply] at floor sq
    refine ⟨floor,?_⟩
    rw [pull]
    calc
      _ ≤ (‖fderiv ℝ v (e y)‖ * ‖e.toContinuousLinearMap‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2
      _ = ‖fderiv ℝ v (e y)‖^2 * ‖e.toContinuousLinearMap‖^2 := mul_pow _ _ _
      _ ≤ _ := by
        dsimp only [f,Function.comp_apply]
        nlinarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg ‖e.toContinuousLinearMap‖)]
  have bounded : ∃ B : ℝ, ∀ y ∈ ball c R \ S, ‖f y‖ ≤ B := by
    by_cases non : (ball c R \ S).Nonempty
    · obtain ⟨p,hp⟩ := non
      obtain ⟨B,_,bd⟩ := Closing.exists_regular_ball_potential_bound_of_growth_and_cubic_tubes
        volume small tube positive (mul_nonneg posA.le (sq_nonneg _)) hp
        (fun y hy => (regularF y hy).differentiableAt (by simp)) growRaw
      exact ⟨B,bd⟩
    · exact ⟨0,fun y hy => (non ⟨y,hy⟩).elim⟩
  apply canonical_smooth_potential_of_soliton_trace_and_cubic_tubes g α τ isOpen_ball closed
    (ball_subset_closedBall.trans inside) small tube f
  · apply contMDiffOn_iff_contDiffOn.mp
    intro y hy
    have inverse := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) α).contMDiffAt
      ((isOpen_extChartAt_target α).mem_nhds (inside (ball_subset_closedBall hy.1)))
    exact ((regular y hy).comp y inverse).contMDiffWithinAt
  · obtain ⟨B,bd⟩ := bounded
    exact fun _ _ member => ⟨B,fun _ hy => bd _ ⟨member hy.1,hy.2⟩⟩
  · intro y hy
    let h := extChartAt I α
    have tgt : y ∈ h.target := inside (ball_subset_closedBall hy.1)
    have same : f ∘ h =ᶠ[𝓝 (h.symm y)] F := by
      filter_upwards [(isOpen_extChartAt_source α).mem_nhds (h.map_target tgt)] with x hx
      exact congrArg F (h.left_inv hx)
    exact (laplacian_congr_of_eventuallyEq (LeviCivita g) g
      ((regular y hy).congr_of_eventuallyEq same) (regular y hy) same).trans (trace y hy)

end RicciFlow.VolumeDichotomy
