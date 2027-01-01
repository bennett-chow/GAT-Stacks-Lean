/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClosure

/-! # Induction over actual radius-controlled generation

The eliminator follows the finite generation derivation, rather than assuming
any bound on the algebraic length of a word. Every actual partial-operation
margin and output cutoff remains available in the induction cases.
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
    (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R)) (hR : 0 < R) (ρ : ℝ)

/-- Prove a property of controlled generated endpoints using the actual unit,
seed, inverse, and multiplication rules. The inverse and product cases retain
membership of their input endpoints as well as their inductive properties. -/
theorem intrinsicShortLoopClosure_induction
    {S : Set (IntrinsicShortLoop g hEnorm p R)} {P : IntrinsicShortLoop g hEnorm p R → Prop}
    (hunit : P (intrinsicShortLoopUnit g hEnorm p hR))
    (hseed : ∀ a ∈ S, P a)
    (hinv : ∀ a b : IntrinsicShortLoop g hEnorm p R,
      a ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S → P a →
      ‖(b : E)‖ = ‖(a : E)‖ → ‖(a : E)‖ + ‖(b : E)‖ < R →
      intrinsicShortLoopDeck g hEnorm p hloc a b = 0 →
      intrinsicShortLoopDeck g hEnorm p hloc b a = 0 → P b)
    (hmul : ∀ a b : IntrinsicShortLoop g hEnorm p R, ∀ hab : ‖(a : E)‖ + ‖(b : E)‖ < R,
      a ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S → P a →
      b ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S → P b →
      ‖(intrinsicShortLoopMul g hEnorm p hloc a b hab : E)‖ < ρ →
      P (intrinsicShortLoopMul g hEnorm p hloc a b hab))
    {a : IntrinsicShortLoop g hEnorm p R}
    (ha : a ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S) : P a := by
  induction ha with
  | unit => exact hunit
  | seed ha => exact hseed _ ha
  | inverse ha hn hb hl hr ih => exact hinv _ _ ha ih hn hb hl hr
  | mul hab ha hb hs iha ihb => exact hmul _ _ hab ha iha hb ihb hs

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
