/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryMetricPotentialExtension
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryMetricPoisson
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryLocalMetricLaplacian

/-! # Smooth extension of the bounded soliton potential from its intrinsic trace -/
noncomputable section
open Set Filter Metric DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Laplacian.MetricExtension MeasureTheory
open scoped Manifold Topology ENNReal ContDiff
namespace RicciFlow.VolumeDichotomy
private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev I := 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I ∞ M] [T2Space M]

/-- On the fixed metric model the intrinsic trace shrinker equation gives a smooth
local extension across a closed spatial set of cubic tube volume. The required
Poisson lift is constructed from the same metric and age on a smaller chart ball. -/
theorem exists_smooth_native_potential_of_soliton_trace_and_cubic_tubes
    (g : SmoothRiemannianMetric I M) (α : M) (τ : ℝ) {O S : Set V}
    (op : IsOpen O) (closed : IsClosed S) (inside : O ⊆ (extChartAt I α).target)
    {C R : ℝ} (hR : 0 < R) (tube : ∀ r, 0 < r → r < R →
      volume (thickening r S) < ⊤ ∧ volume.real (thickening r S) ≤ C * r ^ 3)
    (f : V → ℝ) (smooth : ContDiffOn ℝ ∞ f (O \ S))
    (bound : ∀ K, IsCompact K → K ⊆ O → ∃ B, ∀ y ∈ K \ S, ‖f y‖ ≤ B)
    (eqn : ∀ y ∈ O \ S, laplacian (LeviCivita g) g (f ∘ extChartAt I α)
      ((extChartAt I α).symm y) = 4 / (2 * τ) - metricScalarAt g ((extChartAt I α).symm y))
    (p : V) (hp : p ∈ O) :
    ∃ (W : Set V) (F : V → ℝ), IsOpen W ∧ p ∈ W ∧ W ⊆ O ∧
      ContDiffOn ℝ ∞ F W ∧ EqOn f F (W \ S) := by
  let e := toEuclidean (E := V)
  have po : e p ∈ e '' O := mem_image_of_mem _ hp
  obtain ⟨r,pos,ballIn⟩ := Metric.isOpen_iff.mp (e.toHomeomorph.isOpenMap O op) _ po
  let B := ball (e p) (r/2)
  let U := ball (e p) (r/4)
  have small : closure U ⊆ B :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have large : closure B ⊆ e '' O :=
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans ballIn
  have target : closure B ⊆ chartTargetEuclid (I := I) α := large.trans (image_mono inside)
  have fin : Module.finrank ℝ V = 4 := finrank_euclideanSpace_fin
  obtain ⟨v,sv,poisson⟩ := Closing.exists_metric_soliton_trace_poisson_lift g α τ
    (by rw [fin]; decide) (Ω := B) (U := U) isOpen_ball isBounded_ball
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    target isOpen_ball
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    small
  have inT : U ⊆ chartTargetEuclid (I := I) α :=
    subset_closure.trans (small.trans (subset_closure.trans target))
  have trace := Closing.metric_poisson_lift_intrinsic_trace g α τ isOpen_ball inT sv poisson
  let W := e ⁻¹' U
  have ow : IsOpen W := isOpen_ball.preimage e.continuous
  have pw : p ∈ W := mem_ball_self (show 0 < r/4 by positivity)
  have sub : W ⊆ O := by
    intro y hy
    obtain ⟨z,zO,eq⟩ := large (subset_closure (small (subset_closure hy)))
    exact e.injective eq ▸ zO
  obtain ⟨W',F,ow',pw',sub',sf',equal⟩ :=
    Closing.exists_smooth_extension_of_bounded_metric_poisson_remainder_and_cubic_tubes
      g α ow closed (sub.trans inside) hR tube (smooth.mono (sdiff_subset_sdiff_left sub))
      (sv.comp e.contDiff.contDiffOn (fun _ hy => hy))
      (fun K compact hK => bound K compact (hK.trans sub)) (by
        intro y hy
        rw [eqn y ⟨sub hy.1,hy.2⟩]
        have row := trace (e y) hy.1
        change laplacian (LeviCivita g) g ((v ∘ e) ∘ extChartAt I α)
          ((extChartAt I α).symm (e.symm (e y))) = (Module.finrank ℝ V : ℝ) / (2*τ) -
            metricScalarAt g ((extChartAt I α).symm (e.symm (e y))) at row
        have dim : (Module.finrank ℝ V : ℝ) = 4 := by exact_mod_cast fin
        rw [e.symm_apply_apply,dim] at row
        exact row.symm) pw
  exact ⟨W',F,ow',pw',sub'.trans sub,sf',equal⟩

end RicciFlow.VolumeDichotomy
