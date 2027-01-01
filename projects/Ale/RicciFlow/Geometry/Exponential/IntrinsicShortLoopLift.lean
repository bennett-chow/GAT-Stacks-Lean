/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoop

/-! # The actual reversed second leg of a short-loop product

The local deck map lifts the reversed second radial path from the product
endpoint back to the first endpoint. This identifies transport constructions
with the partial multiplication, without using fundamental-group classes.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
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

/-- Reversing the second radial leg inside its actual deck map lifts the
reversed base geodesic from the actual product endpoint. -/
theorem intrinsicShortLoopMul_reverse_lift
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
    {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (a b : IntrinsicShortLoop g hEnorm p R) (hab : ‖(a : E)‖ + ‖(b : E)‖ < R) :
    isLiftOn (intrinsicFramedExp g hEnorm p)
      (fun t : ℝ => intrinsicGeodesic g hEnorm p (normalFrame g p b) (1 - t))
      (Metric.ball (0 : E) R) (intrinsicShortLoopMul g hEnorm p hloc a b hab : E) 0 1
      (fun t : ℝ => intrinsicShortLoopDeck g hEnorm p hloc a ((1 - t) • (b : E))) := by
  have hr (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(1 - t) • (b : E)‖ ≤ ‖(b : E)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(a : E)‖ + ‖(1 - t) • (b : E)‖ < R := by linarith [hr t ht]
  refine ⟨?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · have hd := intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc a
    apply hd.contMDiffOn.continuousOn.comp (by fun_prop)
    intro t ht
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hb t ht]
  · simp only [sub_zero, one_smul]
    rfl
  · simp only [Metric.mem_ball, dist_zero_right]
    exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc a (hb t ht)).trans_lt (hb t ht)
  · exact (intrinsicShortLoopDeck_proj g hEnorm p hloc a (hb t ht)).trans
      (intrinsicFramedExp_smul g hEnorm p b (1 - t))

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
