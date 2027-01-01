/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.SymmetricFlow
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.ChartEndpoint
import DifferentialGeometry.Geometry.Exponential.NormalBall.MetricBounds
import RicciFlow.Geometry.Exponential.IntrinsicInjectivity

/-! # Actual geodesic phases from small first metric derivatives -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Small first metric derivatives on a controlled ball produce actual geodesic
phases on a fixed time interval, with confinement and actual exponential endpoints.
Higher metric derivatives need only be locally bounded by smoothness. -/
theorem exists_actual_exp_phase_of_small_metric_derivative
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) E) (hcomplete : RiemannianMetricComplete g)
    (q : NNReal) (hq : 0 < q) {r R ε : ℝ} (hr : 0 < r) (hrR : r < R)
    (hqPos : 6 * (q : ℝ) < r) (hε : 0 ≤ ε)
    (hsmall : 3 * ε * (2 * (q : ℝ)) ^ 2 ≤ (2 / 3 : ℝ) * (q : ℝ))
    (hbound : ∀ z ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g.inner z v v ∧ g.inner z v v ≤ 2 * ‖v‖ ^ 2)
    (hderiv : ∀ z ∈ Metric.ball (0 : E) r,
      ‖iteratedFDeriv ℝ (F := E →L[ℝ] E →L[ℝ] ℝ) 1
        (fun x => g.inner x) z‖ ≤ ε) :
    ∃ Φ : (E × E) → ℝ → E × E,
      (∀ z ∈ Metric.closedBall (0 : E × E) q, Φ z 0 = z) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        IsIntegralCurveOn (Φ z)
          (fun _ => MetricKoszul.metricSpray
            ((fun x => g.inner x) : E → E →L[ℝ] E →L[ℝ] ℝ))
          (Icc 0 1)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q, ∀ t ∈ Icc (-1) 1,
        Φ z t ∈ normalPhaseBox r (2 * q)) ∧
      (∀ z ∈ Metric.closedBall (0 : E × E) q,
        (Φ z 1).1 = expMap g z.1 z.2) ∧
      ContDiffOn ℝ ∞ (fun z => (z.1, (Φ z 1).1)) (Metric.ball (0 : E × E) q) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hR : 0 < R := hr.trans hrR
  have hchart : 0 < 4 * R := by positivity
  let c := NormalBallChart.identity (E := E) hchart
  obtain ⟨b₀, hb₀⟩ := NormalBallChart.exists_metricBounds_identity_of_inner_bounds
    g hchart hr hrR (by linarith : R ≤ 4 * R) hbound
  let b : c.MetricBounds g :=
    { b₀ with
      C := fun k => if k = 1 then ε else b₀.C k
      C_nonneg := fun k => by
        split_ifs
        · exact hε
        · exact b₀.C_nonneg k
      deriv := fun k => by
        by_cases hk : k = 1
        · subst k
          simp only [ite_true]
          intro z hz
          rw [NormalBallChart.metric_identity]
          exact hderiv z (by simpa only [hb₀] using hz)
        · simpa only [ite_eq_right hk] using b₀.deriv k }
  have hrMetric : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) b.radius := by
    change Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) b₀.radius
    rw [hb₀]
  have hrQuarter : Metric.ball (0 : E) r ⊆ Metric.ball (0 : E) (c.radius / 4) := by
    apply Metric.ball_subset_ball
    change r ≤ (4 * R) / 4
    linarith
  obtain ⟨Φ, hi, hc, hw, _, hm, _, _, hs⟩ := exists_chartBiflow g c b
    hrMetric hrQuarter q hq hqPos (by simpa only [b, ite_true] using hsmall)
  refine ⟨Φ, hi, ?_, hm, ?_, hs⟩
  · intro z hz
    have h := c.isIntegralCurveOn_metricSpray_of_phase g b hrMetric hrQuarter
      (hw z hz) (hm z hz)
    simpa only [c, NormalBallChart.metric_identity] using h
  · intro z hz
    let _ : RiemannianBundle (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨g.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : E => TangentSpace 𝓘(ℝ, E) x) :=
      ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
    let metricSpace : EMetricSpace E := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) E
    let _ : PseudoEMetricSpace E := metricSpace.toPseudoEMetricSpace
    let _ : @CompleteSpace E metricSpace.toUniformSpace := hcomplete.complete
    have hEnorm : IsMetricNorm (I := 𝓘(ℝ, E)) g :=
      fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := 𝓘(ℝ, E)) g x v
    have h := c.phase_endpoint_eq_expMapIntrinsic g hEnorm hrQuarter (hc z hz)
      (hw z hz) (hm z hz)
    rw [hi z hz] at h
    change (Φ z 1).1 = expMapIntrinsic g hEnorm z.1
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) id z.1 z.2) at h
    rw [mfderiv_id] at h
    exact h.trans (congrFun (expMap_eq_expMapIntrinsic g hEnorm z.1) z.2).symm

end RicciFlow.Geometry.Exponential
