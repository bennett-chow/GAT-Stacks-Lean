/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopLaws

/-! # Restricted inverse laws for actual short-loop deck maps

All identities use the actual partial products and their proved composition
law. Explicit budgets keep every argument inside the controlled radial ball.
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
  {R : ℝ}

variable (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
  (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))

/-- An actual inverse endpoint gives inverse deck maps on their common budget. -/
theorem intrinsicShortLoopDeck_inverse_comp
    (a b : IntrinsicShortLoop g hEnorm p R)
    (hba : intrinsicShortLoopDeck g hEnorm p hloc b a = 0)
    {x : E} (hx : ‖(b : E)‖ + ‖(a : E)‖ + ‖x‖ < R) :
    intrinsicShortLoopDeck g hEnorm p hloc b
      (intrinsicShortLoopDeck g hEnorm p hloc a x) = x := by
  have hR : 0 < R := (norm_nonneg (a : E)).trans_lt a.property.1
  have hab : ‖(b : E)‖ + ‖(a : E)‖ < R := by linarith [norm_nonneg x]
  have hprod : intrinsicShortLoopMul g hEnorm p hloc b a hab =
      intrinsicShortLoopUnit g hEnorm p hR := Subtype.ext hba
  have hh := intrinsicShortLoopDeck_mul g hEnorm p hloc b a hab
    (show x ∈ Metric.ball (0 : E) (R - (‖(b : E)‖ + ‖(a : E)‖)) by
      simp only [Metric.mem_ball, dist_zero_right]; linarith)
  rw [hprod] at hh
  exact hh.trans (intrinsicShortLoopDeck_unit g hEnorm p hloc hR (by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg (a : E), norm_nonneg (b : E)]))

/-- A left and a right inverse of an actual loop agree under a common budget. -/
theorem intrinsicShortLoop_inverse_eq
    (a b c : IntrinsicShortLoop g hEnorm p R)
    (hab : intrinsicShortLoopDeck g hEnorm p hloc a b = 0)
    (hca : intrinsicShortLoopDeck g hEnorm p hloc c a = 0)
    (hbudget : ‖(c : E)‖ + ‖(a : E)‖ + ‖(b : E)‖ < R) : c = b := by
  apply Subtype.ext
  have hh := intrinsicShortLoopDeck_inverse_comp g hEnorm p hloc a c hca hbudget
  rw [hab, intrinsicShortLoopDeck_zero] at hh
  exact hh

/-- The inverse of an actual product is the reversed product of its actual
inverses. The factor-three budget is deliberately generous and explicit. -/
theorem intrinsicShortLoopMul_inverse
    (a b ai bi ci : IntrinsicShortLoop g hEnorm p R)
    (hai : ‖(ai : E)‖ ≤ ‖(a : E)‖) (hbi : ‖(bi : E)‖ ≤ ‖(b : E)‖)
    (hci : ‖(ci : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖)
    (ha : intrinsicShortLoopDeck g hEnorm p hloc ai a = 0)
    (hb : intrinsicShortLoopDeck g hEnorm p hloc bi b = 0)
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hc : intrinsicShortLoopDeck g hEnorm p hloc
      (intrinsicShortLoopMul g hEnorm p hloc a b hab) ci = 0)
    (hbudget : 3 * (‖(a : E)‖ + ‖(b : E)‖) < R) :
    intrinsicShortLoopMul g hEnorm p hloc bi ai (by linarith) = ci := by
  let c := intrinsicShortLoopMul g hEnorm p hloc a b hab
  let d := intrinsicShortLoopMul g hEnorm p hloc bi ai (by linarith)
  have hcn : ‖(c : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ :=
    intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  have hdn : ‖(d : E)‖ ≤ ‖(bi : E)‖ + ‖(ai : E)‖ :=
    intrinsicShortLoopMul_norm_le g hEnorm p hloc bi ai (by linarith)
  have hdc : intrinsicShortLoopDeck g hEnorm p hloc d c = 0 := by
    have hh := intrinsicShortLoopDeck_mul g hEnorm p hloc bi ai (by linarith)
      (show (c : E) ∈ Metric.ball (0 : E) (R - (‖(bi : E)‖ + ‖(ai : E)‖)) by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    have ha' : intrinsicShortLoopDeck g hEnorm p hloc ai c = b :=
      intrinsicShortLoopDeck_inverse_comp g hEnorm p hloc a ai ha (by
        linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    exact hh.symm.trans ((congrArg (intrinsicShortLoopDeck g hEnorm p hloc bi) ha').trans hb)
  exact intrinsicShortLoop_inverse_eq g hEnorm p hloc c ci d hc hdc (by linarith)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
