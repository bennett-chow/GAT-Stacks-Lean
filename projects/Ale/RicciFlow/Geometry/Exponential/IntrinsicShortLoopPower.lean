/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopLaws

/-! # Actual powers of a short loop within their length budget

Powers are iterates of the actual local deck map at zero. The budget ensures
every intermediate iterate remains inside the domain where projection and
length estimates have already been proved.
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
variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M)
  {R : ℝ} (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))

/-- The actual deck iterates remain over the base point and have the linear
length bound whenever the full iteration budget fits in the controlled ball. -/
theorem intrinsicShortLoopDeck_iterate
    (a : IntrinsicShortLoop g hEnorm p R) (n : ℕ) (hn : (n : ℝ) * ‖(a : E)‖ < R) :
    ‖(intrinsicShortLoopDeck g hEnorm p hloc a)^[n] 0‖ ≤ (n : ℝ) * ‖(a : E)‖ ∧
      intrinsicFramedExp g hEnorm p ((intrinsicShortLoopDeck g hEnorm p hloc a)^[n] 0) = p := by
  induction n with
  | zero =>
    constructor
    · simp only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul, norm_zero, le_refl]
    · exact intrinsicFrame_zero g hEnorm p
  | succ n ih =>
    have hn' : (n : ℝ) * ‖(a : E)‖ < R := by
      push_cast at hn
      nlinarith [norm_nonneg (a : E)]
    obtain ⟨hbound, hproj⟩ := ih hn'
    have hbudget : ‖(a : E)‖ +
        ‖(intrinsicShortLoopDeck g hEnorm p hloc a)^[n] 0‖ < R := by
      push_cast at hn
      nlinarith
    rw [Function.iterate_succ_apply']
    refine ⟨(intrinsicShortLoopDeck_norm_le g hEnorm p hloc a hbudget).trans ?_,
      (intrinsicShortLoopDeck_proj g hEnorm p hloc a hbudget).trans hproj⟩
    push_cast
    nlinarith

/-- The actual short-loop power, with its precise admissible length budget. -/
def intrinsicShortLoopPow (a : IntrinsicShortLoop g hEnorm p R) (n : ℕ)
    (hn : (n : ℝ) * ‖(a : E)‖ < R) : IntrinsicShortLoop g hEnorm p R :=
  ⟨(intrinsicShortLoopDeck g hEnorm p hloc a)^[n] 0,
    ((intrinsicShortLoopDeck_iterate g hEnorm p hloc a n hn).1.trans_lt hn),
    (intrinsicShortLoopDeck_iterate g hEnorm p hloc a n hn).2⟩

/-- Actual power length grows by at most the number of factors. -/
theorem intrinsicShortLoopPow_norm_le (a : IntrinsicShortLoop g hEnorm p R) (n : ℕ)
    (hn : (n : ℝ) * ‖(a : E)‖ < R) :
    ‖(intrinsicShortLoopPow g hEnorm p hloc a n hn : E)‖ ≤ (n : ℝ) * ‖(a : E)‖ :=
  (intrinsicShortLoopDeck_iterate g hEnorm p hloc a n hn).1

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
