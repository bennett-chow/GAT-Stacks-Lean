/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoop

/-! # Unit and restricted associativity for actual short loops -/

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

/-- The constant short loop is the zero launch vector. -/
def intrinsicShortLoopUnit (hR : 0 < R) : IntrinsicShortLoop g hEnorm p R :=
  ⟨0, by simpa only [norm_zero] using hR, intrinsicFrame_zero g hEnorm p⟩

variable (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
  (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))

/-- The actual deck map of the constant loop is the identity on its whole domain. -/
theorem intrinsicShortLoopDeck_unit (hR : 0 < R) :
    EqOn (intrinsicShortLoopDeck g hEnorm p hloc (intrinsicShortLoopUnit g hEnorm p hR))
      id (Metric.ball (0 : E) R) := by
  let a := intrinsicShortLoopUnit g hEnorm p hR
  have ha : (a : E) = 0 := rfl
  have hd := intrinsicShortLoopDeck_isLocalDiffeomorphOn g hEnorm p hloc a
  have hc := hd.contMDiffOn.continuousOn
  rw [ha, norm_zero, sub_zero] at hc
  apply hloc.eqOn_lifts_of_isPreconnected Metric.isOpen_ball (convex_ball _ _).isPreconnected
    hc continuousOn_id
  · intro x hx
    have hx' : ‖(a : E)‖ + ‖x‖ < R := by
      simpa only [ha, norm_zero, zero_add, Metric.mem_ball, dist_zero_right] using hx
    have hb := intrinsicShortLoopDeck_norm_le g hEnorm p hloc a hx'
    simp only [Metric.mem_ball, dist_zero_right]
    exact hb.trans_lt hx'
  · exact fun _ hx => hx
  · intro x hx
    exact intrinsicShortLoopDeck_proj g hEnorm p hloc a (by
      simpa only [ha, norm_zero, zero_add, Metric.mem_ball, dist_zero_right] using hx)
  · exact Metric.mem_ball_self hR
  · exact (intrinsicShortLoopDeck_zero g hEnorm p hloc a).trans ha

/-- The constant loop is a left unit for the actual partial product. -/
theorem intrinsicShortLoopUnit_mul (hR : 0 < R) (a : IntrinsicShortLoop g hEnorm p R) :
    intrinsicShortLoopMul g hEnorm p hloc (intrinsicShortLoopUnit g hEnorm p hR) a
      (by simpa only [intrinsicShortLoopUnit, norm_zero, zero_add] using a.property.1) = a := by
  apply Subtype.ext
  exact intrinsicShortLoopDeck_unit g hEnorm p hloc hR (by
    simpa only [Metric.mem_ball, dist_zero_right] using a.property.1)

/-- The constant loop is a right unit for the actual partial product. -/
theorem intrinsicShortLoopMul_unit (hR : 0 < R) (a : IntrinsicShortLoop g hEnorm p R) :
    intrinsicShortLoopMul g hEnorm p hloc a (intrinsicShortLoopUnit g hEnorm p hR)
      (by simpa only [intrinsicShortLoopUnit, norm_zero, add_zero] using a.property.1) = a := by
  apply Subtype.ext
  exact intrinsicShortLoopDeck_zero g hEnorm p hloc a

/-- Restricted associativity holds whenever the sum of all three actual
loop lengths is less than the local-diffeomorphism radius. The intermediate
product length budgets follow from the proved triangle bound. -/
theorem intrinsicShortLoopMul_assoc (a b c : IntrinsicShortLoop g hEnorm p R)
    (habc : ‖(a : E)‖ + ‖(b : E)‖ + ‖(c : E)‖ < R) :
    let hab : ‖(a : E)‖ + ‖(b : E)‖ < R := by linarith [norm_nonneg (c : E)]
    let hbc : ‖(b : E)‖ + ‖(c : E)‖ < R := by linarith [norm_nonneg (a : E)]
    let ab := intrinsicShortLoopMul g hEnorm p hloc a b hab
    let bc := intrinsicShortLoopMul g hEnorm p hloc b c hbc
    intrinsicShortLoopMul g hEnorm p hloc ab c (by
      have h := intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
      change ‖(ab : E)‖ ≤ ‖(a : E)‖ + ‖(b : E)‖ at h
      linarith) =
    intrinsicShortLoopMul g hEnorm p hloc a bc (by
      have h := intrinsicShortLoopMul_norm_le g hEnorm p hloc b c hbc
      change ‖(bc : E)‖ ≤ ‖(b : E)‖ + ‖(c : E)‖ at h
      linarith) := by
  dsimp only
  apply Subtype.ext
  exact (intrinsicShortLoopDeck_mul g hEnorm p hloc a b
    (by linarith [norm_nonneg (c : E)]) (show (c : E) ∈
      Metric.ball (0 : E) (R - (‖(a : E)‖ + ‖(b : E)‖)) from by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith)).symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
