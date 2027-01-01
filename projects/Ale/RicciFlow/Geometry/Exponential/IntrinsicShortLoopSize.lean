/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotation

/-! # Rotation and curvature-scaled length of an actual short loop

The size is the maximum of actual orthogonal rotation deviation and
`sqrt(K)` times launch length. It is a nonnegative control quantity; no
global group or norm structure on the restricted loop set is claimed.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Connection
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
  {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
  (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
  (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
  (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
    G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)

/-- Actual rotation deviation together with curvature-scaled loop length. -/
def intrinsicShortLoopSize (K : ℝ) (a : IntrinsicShortLoop g hEnorm p R) : ℝ :=
  max ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
    ContinuousLinearMap.id ℝ E‖ (Real.sqrt K * ‖(a : E)‖)

/-- The actual short-loop control quantity is nonnegative. -/
theorem intrinsicShortLoopSize_nonneg (K : ℝ) (a : IntrinsicShortLoop g hEnorm p R) :
    0 ≤ intrinsicShortLoopSize g hEnorm p hloc G e ho hmetric K a :=
  (norm_nonneg _).trans (le_max_left _ _)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
