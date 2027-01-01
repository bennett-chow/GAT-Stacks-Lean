/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.PointedConvergence
import RicciFlow.Geometry.Exponential.EuclideanMetricComparison
import RicciFlow.Geometry.Exponential.CoordinateInjectivity

/-! # Canonical injectivity grows under smooth Euclidean coordinate convergence -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (P : ℕ → Type*) [∀ i, TopologicalSpace (P i)] [∀ i, ChartedSpace H (P i)]
  [∀ i, IsManifold I ∞ (P i)] [∀ i, T2Space (P i)] [∀ i, SigmaCompactSpace (P i)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Smooth convergence to Euclidean on the original fixed spatial ball forces
canonical intrinsic injectivity greater than L. Metric comparison, exponential
convergence and tangent identifications are constructed internally. -/
theorem eventually_intrinsicInjectivityRadiusOf_gt_of_euclidean_coordinates
    (g : ∀ i, SmoothRiemannianMetric I (P i))
    (hcomplete : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, P i) (c : ∀ i, NormalBallChart (I := I) (p i))
    {L : ℝ} (hL : 0 < L) (hc : ∀ i, (c i).radius = 20 * (L + 1))
    (hconv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (20 * (L + 1)))
      (fun i => (c i).metric (g i)) (fun _ => innerSL ℝ (E := E))) :
    ∀ᶠ i in atTop,
      ENNReal.ofReal (L + 1) ≤ intrinsicInjectivityRadiusOf (g i) (hcomplete i) (p i) ∧
      ENNReal.ofReal L < intrinsicInjectivityRadiusOf (g i) (hcomplete i) (p i) := by
  have hsub (i : ℕ) : Metric.ball (0 : E) (19 * (L + 1)) ⊆
      Metric.ball (0 : E) (c i).radius := by
    rw [hc i]
    exact Metric.ball_subset_ball (by linarith)
  let d (i : ℕ) : NormalBallChart (I := I) (p i) :=
    { c i with
      radius := 19 * (L + 1)
      radius_pos := by linarith
      ball_subset := (hsub i).trans (c i).ball_subset
      smooth_to := (c i).smooth_to.mono (hsub i)
      smooth_inv := (c i).smooth_inv.mono (Set.image_mono (hsub i)) }
  have hbound := eventually_half_double_of_euclidean_coefficients
    (fun i => (c i).metric (g i)) (by linarith : 19 * (L + 1) < 20 * (L + 1)) hconv
  have hb : ∀ᶠ i in atTop, ∀ z ∈ Metric.ball (0 : E) (19 * (L + 1)), ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (d i).metric (g i) z v v ∧
      (d i).metric (g i) z v v ≤ 2 * ‖v‖ ^ 2 := by
    filter_upwards [hbound] with i hi z hz v
    exact hi z (Metric.ball_subset_closedBall hz) v
  have hcv : MapCInfConvergenceOnCompacts (Metric.ball (0 : E) (19 * (L + 1)))
      (fun i => (d i).metric (g i)) (fun _ => innerSL ℝ (E := E)) := by
    intro K hK hKU
    exact hconv K hK (hKU.trans (Metric.ball_subset_ball (by linarith)))
  let q : NNReal := ⟨3 * (L + 1), by positivity⟩
  have hq : 0 < q := by change (0 : ℝ) < 3 * (L + 1); linarith
  have hqR : 6 * (q : ℝ) < 19 * (L + 1) := by
    change 6 * (3 * (L + 1)) < 19 * (L + 1)
    linarith
  have ha : 2 * (L + 1) < (q : ℝ) := by
    change 2 * (L + 1) < 3 * (L + 1)
    linarith
  have he := coordinate_exponential_convergence P g hcomplete p d (fun _ => rfl)
    q hq hqR ha hb hcv
  have hz (i : ℕ) : (0 : E) ∈ (c i).hom.source :=
    (c i).ball_subset (by simpa only [Metric.mem_ball, dist_self] using (c i).radius_pos)
  let D (i : ℕ) :=
    ((c i).hom.isLocalDiffeomorphAt 𝓘(ℝ, E) I 1 (hz i)).mfderivToContinuousLinearEquiv
      (by norm_num)
  let F (i : ℕ) : E ≃L[ℝ] TangentSpace I (p i) :=
    (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) 0).symm.trans
      ((D i).trans
        ((tangentSpaceModelContinuousLinearEquiv (I := I) ((c i).hom 0)).trans
          (tangentSpaceModelContinuousLinearEquiv (I := I) (p i)).symm))
  have hlower : ∀ᶠ i in atTop, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (g i).inner (p i) (F i v) (F i v) := by
    filter_upwards [hbound] with i hi v
    have h := (hi 0 (by simp only [Metric.mem_closedBall, dist_self]; linarith) v).1
    have hm : (c i).metric (g i) 0 v v = (g i).inner (p i) (F i v) (F i v) := by
      rw [NormalBallChart.metric_apply, (c i).map_zero]
      rfl
    rwa [hm] at h
  exact eventually_intrinsicInjectivityRadiusOf_gt_of_coordinate_fderiv P g hcomplete p F
    (fun i => (c i).inv) hL hlower he.2.2 he.2.1

end RicciFlow.Geometry.Exponential
