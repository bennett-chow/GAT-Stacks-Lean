import Continuation.SignatureNormalDensity.Jacobian
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-! Smooth inverse coordinates and normalized density on the original normal ball. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

namespace NormalCoordinates
open VolumeComparison

theorem normal_chart_at_cont_mdiff_at_infty
    (g : SmoothRiemannianMetric I M) (p : M) {v : E}
    (hv : ‖v‖ < expMapC2Radius g p) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (normalChartAt g p)
      (expMap g p (show TangentSpace I p from v)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Ψ := expMapDiffeo g p
  have hvS : v ∈ Ψ.source := mem_expMapDiffeo_source_of_norm_lt_radius g p hv
  have hC1 := Ψ.isLocalDiffeomorphAt 𝓘(ℝ, E) I 1 hvS
  have hvB : v ∈ Metric.ball (0 : E) (expMapC2Radius g p) := by simpa using hv
  have hD : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ Ψ v :=
    TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (expMapDiffeo_contMDiffOn_ball g p)
      Metric.isOpen_ball hvB (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, E)))
      (by simp) (hC1.mfderivToContinuousLinearEquiv_coe one_ne_zero)
  have hvT : Ψ v ∈ (normalChartAt g p).source := Ψ.map_source hvS
  have hc : ContinuousAt (normalChartAt g p) (Ψ v) :=
    (normalChartAt_contMDiffOn g p).continuousOn.continuousAt
      ((normalChartAt g p).open_source.mem_nhds hvT)
  have hinv : normalChartAt g p (Ψ v) = v := Ψ.left_inv hvS
  have hpre : ∀ᶠ q in 𝓝 (Ψ v), normalChartAt g p q ∈ hD.localInverse.target := by
    apply hc.preimage_mem_nhds
    rw [hinv]
    exact hD.localInverse.open_target.mem_nhds hD.localInverse_mem_target
  have heq : normalChartAt g p =ᶠ[𝓝 (Ψ v)] hD.localInverse := by
    filter_upwards [hpre, (normalChartAt g p).open_source.mem_nhds hvT] with q hq hqs
    have h := hD.localInverse_left_inv hq
    have hright : Ψ (normalChartAt g p q) = q := Ψ.right_inv hqs
    rw [hright] at h
    exact h.symm
  have h := hD.contMDiffAt_localInverse.congr_of_eventuallyEq heq
  rw [show Ψ v = expMap g p (show TangentSpace I p from v) from
    expMapDiffeo_apply_eq g p hvS] at h
  exact h

theorem normal_chart_at_cont_mdiff_on_infty
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffOn I 𝓘(ℝ, E) ∞ (normalChartAt g p)
      ((fun v : E => expMap g p (show TangentSpace I p from v)) ''
        Metric.ball (0 : E) (expMapC2Radius g p)) := by
  rintro q ⟨v, hv, rfl⟩
  exact (normal_chart_at_cont_mdiff_at_infty g p (by simpa using hv)).contMDiffWithinAt

end NormalCoordinates
namespace VolumeComparison
open NormalCoordinates

private theorem normalChart_ball_preimage_isOpen
    (g : SmoothRiemannianMetric I M) (p : M) :
    IsOpen ((normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) :=
  (normalChartAt_contMDiffOn g p).continuousOn.isOpen_inter_preimage
    (normalChartAt g p).open_source Metric.isOpen_ball

private theorem normalChart_ball_preimage_mem
    (g : SmoothRiemannianMetric I M) (p : M) :
    p ∈ (normalChartAt g p).source ∩
      (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p) := by
  refine ⟨normalChartAt_source g p, ?_⟩
  change normalChartAt g p p ∈ Metric.ball (0 : E) (expMapC2Radius g p)
  rw [normalChartAt_centre]
  exact Metric.mem_ball_self (expMapC2Radius_pos g p)

theorem contMDiffOn_normalJacobian_inv_sqrt
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹)
      ((normalChartAt g p).source ∩
        (normalChartAt g p) ⁻¹' Metric.ball (0 : E) (expMapC2Radius g p)) := by
  intro q hq
  have hqball : normalChartAt g p q ∈ Metric.ball (0 : E) (expMapC2Radius g p) := hq.2
  have heq : expMap g p (show TangentSpace I p from normalChartAt g p q) = q := by
    rw [← normalChartAt_symm_apply g p ((normalChartAt g p).map_source hq.1)]
    exact (normalChartAt g p).left_inv hq.1
  have hc := normal_chart_at_cont_mdiff_at_infty g p
    (show ‖normalChartAt g p q‖ < expMapC2Radius g p by simpa using hqball)
  rw [heq] at hc
  have hj := (contDiffOn_normalJacobian_inv_sqrt g p).contDiffAt
    (Metric.isOpen_ball.mem_nhds hqball)
  exact (hj.contMDiffAt.comp q hc).contMDiffWithinAt

theorem contMDiffAt_normalJacobian_inv_sqrt_centre
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p :=
  (contMDiffOn_normalJacobian_inv_sqrt g p).contMDiffAt
    ((normalChart_ball_preimage_isOpen g p).mem_nhds (normalChart_ball_preimage_mem g p))

end VolumeComparison
end DifferentialGeometry.Geometry.Riemannian
