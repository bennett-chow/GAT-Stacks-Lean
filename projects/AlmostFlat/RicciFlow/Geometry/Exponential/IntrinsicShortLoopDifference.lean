/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopMetric
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopReverse
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopInverseLaws

/-! # Short right differences of actual loop endpoints

Nearby actual launch vectors have an actual right factor with controlled
length. The factor is constructed with the reversed first loop; the actual
local deck Lipschitz estimate controls its norm. Every product stays within
an explicit radial budget.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ}
  (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
  (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)

variable (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
  (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)

include hmetric hcomp in
/-- An actual short right factor joins two nearby loop endpoints. Both its
small difference bound and the admissible product budget are constructed. -/
theorem exists_intrinsicShortLoop_rightFactor
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hbudget : 2 * ‖(a : E)‖ + ‖(b : E)‖ < R) :
    ∃ c : IntrinsicShortLoop g hEnorm p R,
      ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ ∧
      ‖(c : E)‖ ≤ 2 * ‖(b : E) - (a : E)‖ ∧
      ‖(a : E)‖ + ‖(c : E)‖ < R ∧
      intrinsicShortLoopDeck g hEnorm p hloc a c = (b : E) := by
  obtain ⟨ai, hai, _, haai, haia⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc a (by linarith [norm_nonneg (b : E)])
  have haib : ‖(ai : E)‖ + ‖(b : E)‖ < R := by
    rw [hai]
    linarith [norm_nonneg (a : E)]
  let c := intrinsicShortLoopMul g hEnorm p hloc ai b haib
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ := by
    have hh := intrinsicShortLoopMul_norm_le g hEnorm p hloc ai b haib
    simpa only [hai] using hh
  refine ⟨c, hcn, ?_, by linarith, ?_⟩
  · have hLip := lipschitzOnWith_intrinsicShortLoopDeck g hEnorm p hloc G hmetric hcomp ai
    have hh := hLip.dist_le_mul (b : E) (by
      simp only [Metric.mem_ball, dist_zero_right]
      linarith) (a : E) (by
      simp only [Metric.mem_ball, dist_zero_right]
      rw [hai]
      linarith [norm_nonneg (b : E)])
    rw [haia] at hh
    simpa only [c, intrinsicShortLoopMul, dist_eq_norm, sub_zero, NNReal.coe_ofNat] using hh
  · exact intrinsicShortLoopDeck_inverse_comp g hEnorm p hloc ai a haai (by
      rw [hai]
      linarith)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
