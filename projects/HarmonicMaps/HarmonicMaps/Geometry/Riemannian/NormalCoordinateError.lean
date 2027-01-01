/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.NormalExponentialCurvature
import DifferentialGeometry.Topology.VectorField.Pushforward
import HarmonicMaps.Geometry.Riemannian.LocalFramedMovingCenterGradient


/-! # Moving-center error in the actual coordinates of a supplied normal chart

The original exponential length bound derives finite distances for both
coordinate points. No second chart or inverse-radius premise is required.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The literal coordinate error holds throughout the smaller closed ball
for the same chart and arbitrary shift in that ball. -/
theorem framed_normal_coordinate_moving_center_error
    (g : SmoothRiemannianMetric I M) (x : M) {K R r : ℝ} (hR : 0 < R)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Φ.source = Metric.ball (0 : E) R)
    (htgt : Φ.target = riemannianBallOf g x R) (hΦ : Φ.toFun = framedExpMap g x)
    (ξ : E) (hξ : ‖ξ‖ ≤ r) (hwindow : 2 * r < R)
    (hcompactx : IsCompact (riemannianClosedBallOf g x R))
    (hcompacty : IsCompact (riemannianClosedBallOf g (Φ ξ) R))
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 2)
    (hinjy : InjOn (framedExpMap g (Φ ξ)) (Metric.ball (0 : E) R))
    (hsecx : ∀ q ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (hsecy : ∀ q ∈ riemannianBallOf g (Φ ξ) R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2) :
    ∀ z : E, ‖z‖ ≤ r →
      let q := Φ z
      let Yx := gradFun g (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g x a).toReal ^ 2) q
      let Yy := gradFun g
        (fun a => (1 / 2 : ℝ) * (riemannianEDistOf g (Φ ξ) a).toReal ^ 2) q
      let Z := Yx - Yy - mfderiv 𝓘(ℝ, E) I Φ z ξ
      Real.sqrt (g.inner q Z Z) ≤ (46 / 15 : ℝ) * K ^ 2 * r ^ 3 := by
  have hr : 0 ≤ r := (norm_nonneg ξ).trans hξ
  have hrR : r < R := by linarith
  have hmem (w : E) (hw : ‖w‖ ≤ r) : w ∈ Φ.source := by
    rw [hsrc, Metric.mem_ball, dist_zero_right]
    exact hw.trans_lt hrR
  have hinjx : InjOn (framedExpMap g x) (Metric.ball (0 : E) R) := by
    rw [← hsrc, ← hΦ]
    exact Φ.injOn
  have hbound (w : E) (hw : ‖w‖ ≤ r) :
      riemannianEDistOf g x (Φ w) ≤ ENNReal.ofReal ‖w‖ := by
    have hb := riemannianEDistOf_expMap_le g x
      (exp_dom_of_inj g x hinjx (hsrc ▸ hmem w hw))
    rw [normalFrame_sqrt] at hb
    change riemannianEDistOf g x (framedExpMap g x w) ≤ _ at hb
    rw [← hΦ] at hb
    exact hb
  have hfin (w : E) (hw : ‖w‖ ≤ r) : riemannianEDistOf g x (Φ w) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound w hw)
  have hdist (w : E) (hw : ‖w‖ ≤ r) : (riemannianEDistOf g x (Φ w)).toReal ≤ r :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound w hw)).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg w))).trans hw
  obtain ⟨_, he⟩ := framed_inverse_direction_squaredDistance_comparison_of_finite_edist
    g x (Φ ξ) hR hcompactx hcompacty hsmall hinjy hsecx hsecy Φ hsrc htgt hΦ
    hwindow (hfin ξ hξ) (hdist ξ hξ)
  intro z hz
  have hb := he (Φ z) (hfin z hz) (hdist z hz)
  have hd := DifferentialGeometry.VectorField.mpullback_symm_partialDiffeomorph_apply
    Φ (by simp) (fun _ => ξ) (hmem z hz)
  have hc : (fun w : E => (Φ.symm (Φ ξ) : TangentSpace 𝓘(ℝ, E) w)) =
      (fun w : E => (ξ : TangentSpace 𝓘(ℝ, E) w)) := by
    funext w
    exact Φ.left_inv (hmem ξ hξ)
  dsimp only at hb
  rw [hc, hd] at hb
  exact hb

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
