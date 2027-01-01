import Continuation.SignatureNormalDensityJets.All
import Continuation.SignatureNormalDensity.Pullback

/-! The first manifold derivative of the original normalized inverse-square-root Jacobian. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open NormalCoordinates Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem mvfderiv_normalJacobian_inv_sqrt_centre
    (g : SmoothRiemannianMetric I M) (p : M) :
    mvfderiv I (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p = 0 := by
  let F := fun v : E => (Real.sqrt (normalJacobian g p v))⁻¹
  let f := fun q => F (normalChartAt g p q)
  have hF : DifferentiableAt ℝ F (normalChartAt g p p) := by
    rw [normalChartAt_centre]
    have hs := (contDiffOn_normalJacobian_inv_sqrt g p).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (expMapC2Radius_pos g p)))
    exact hs.differentiableAt (by simp)
  have hC : MDifferentiableAt I 𝓘(ℝ, E) (normalChartAt g p) p :=
    ((normalChartAt_contMDiffOn g p).contMDiffAt
      ((normalChartAt g p).open_source.mem_nhds (normalChartAt_source g p))).mdifferentiableAt
        (by simp)
  have hD : mfderiv I 𝓘(ℝ, ℝ) f p = 0 := by
    rw [show f = F ∘ normalChartAt g p from rfl,
      mfderiv_comp p hF.mdifferentiableAt hC, mfderiv_eq_fderiv, normalChartAt_centre]
    rw [show fderiv ℝ F 0 = 0 from fderiv_normalJacobian_inv_sqrt_zero g p]
    ext v
    rfl
  change mvfderiv I f p = 0
  simp only [mvfderiv, hD, ContinuousLinearMap.comp_zero]

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
