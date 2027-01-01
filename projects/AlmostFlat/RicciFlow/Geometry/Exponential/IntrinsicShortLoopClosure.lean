/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopLaws
import RicciFlow.Geometry.Exponential.IntrinsicFiberCount
import Mathlib.Order.Closure

/-! # Radius-controlled generation by actual short loops

The closure includes the constant loop, generators, actual two-sided inverse
endpoints inside their valid domain, and actual products whose result remains
shorter than the cutoff. No global associativity or group structure is assumed.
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

private inductive Generated (S : Set (IntrinsicShortLoop g hEnorm p R)) :
    IntrinsicShortLoop g hEnorm p R → Prop
  | unit : Generated S (intrinsicShortLoopUnit g hEnorm p hR)
  | seed {a : IntrinsicShortLoop g hEnorm p R} : a ∈ S → Generated S a
  | inverse {a b : IntrinsicShortLoop g hEnorm p R} :
      Generated S a → ‖(b : E)‖ = ‖(a : E)‖ →
      ‖(a : E)‖ + ‖(b : E)‖ < R →
      intrinsicShortLoopDeck g hEnorm p hloc a b = 0 →
      intrinsicShortLoopDeck g hEnorm p hloc b a = 0 → Generated S b
  | mul {a b : IntrinsicShortLoop g hEnorm p R}
      (hab : ‖(a : E)‖ + ‖(b : E)‖ < R) : Generated S a → Generated S b →
      ‖(intrinsicShortLoopMul g hEnorm p hloc a b hab : E)‖ < ρ →
      Generated S (intrinsicShortLoopMul g hEnorm p hloc a b hab)

/-- Length-controlled closure on actual short loops. Inverse and multiplication
rules retain the actual endpoint equations and all partial-operation budgets. -/
def intrinsicShortLoopClosure : ClosureOperator (Set (IntrinsicShortLoop g hEnorm p R)) :=
  ClosureOperator.mk₂ (fun S => {a | Generated g hEnorm p hloc hR ρ S a})
    (fun _ _ ha => Generated.seed ha) (by
      intro S T hST a ha
      induction ha with
      | unit => exact Generated.unit
      | seed ha => exact hST ha
      | inverse _ hn hb hl hr ih => exact Generated.inverse ih hn hb hl hr
      | mul hab _ _ hshort iha ihb => exact Generated.mul hab iha ihb hshort)

/-- The constant loop belongs to every radius-controlled closure. -/
theorem intrinsicShortLoopUnit_mem_closure (S : Set (IntrinsicShortLoop g hEnorm p R)) :
    intrinsicShortLoopUnit g hEnorm p hR ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S :=
  Generated.unit

/-- Actual two-sided inverse endpoints belong to the closure whenever their
common operation domain is valid. The length equality controls the cutoff. -/
theorem intrinsicShortLoop_inverse_mem_closure
    {S : Set (IntrinsicShortLoop g hEnorm p R)} {a b : IntrinsicShortLoop g hEnorm p R}
    (ha : a ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S)
    (hn : ‖(b : E)‖ = ‖(a : E)‖) (hbudget : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hl : intrinsicShortLoopDeck g hEnorm p hloc a b = 0)
    (hr : intrinsicShortLoopDeck g hEnorm p hloc b a = 0) :
    b ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S :=
  Generated.inverse ha hn hbudget hl hr

/-- A valid actual product remains in the closure if its resulting launch
vector is shorter than the cutoff; its sum of input lengths need not be. -/
theorem intrinsicShortLoopMul_mem_closure
    {S : Set (IntrinsicShortLoop g hEnorm p R)} {a b : IntrinsicShortLoop g hEnorm p R}
    (ha : a ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S)
    (hb : b ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S)
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hshort : ‖(intrinsicShortLoopMul g hEnorm p hloc a b hab : E)‖ < ρ) :
    intrinsicShortLoopMul g hEnorm p hloc a b hab ∈
      intrinsicShortLoopClosure g hEnorm p hloc hR ρ S :=
  Generated.mul hab ha hb hshort

/-- With positive cutoff and short generators, every generated endpoint stays
strictly inside the cutoff ball. This does not assert any rotation bound. -/
theorem norm_lt_of_mem_intrinsicShortLoopClosure (hρ : 0 < ρ)
    {S : Set (IntrinsicShortLoop g hEnorm p R)} (hS : ∀ a ∈ S, ‖(a : E)‖ < ρ)
    {a : IntrinsicShortLoop g hEnorm p R}
    (ha : a ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ S) : ‖(a : E)‖ < ρ := by
  change Generated g hEnorm p hloc hR ρ S a at ha
  induction ha with
  | unit => simpa only [intrinsicShortLoopUnit, norm_zero] using hρ
  | seed ha => exact hS _ ha
  | inverse _ hn _ _ _ ih => rwa [hn]
  | mul _ _ _ hs _ _ => exact hs

/-- Radius-controlled generation is finite when the cutoff has a strict margin
inside the local-diffeomorphism chart. Finiteness is proved from the actual fiber. -/
theorem finite_intrinsicShortLoopClosure (hρ : 0 < ρ) (hρR : ρ < R)
    {S : Set (IntrinsicShortLoop g hEnorm p R)} (hS : ∀ a ∈ S, ‖(a : E)‖ < ρ) :
    (intrinsicShortLoopClosure g hEnorm p hloc hR ρ S).Finite := by
  have hf := (finite_intrinsicFramedExp_fiber_ball g hEnorm p p hρR hloc).preimage
    (f := fun a : IntrinsicShortLoop g hEnorm p R => (a : E)) Subtype.val_injective.injOn
  apply hf.subset
  intro a ha
  refine ⟨?_, a.property.2⟩
  simpa only [Metric.mem_ball, dist_zero_right] using
    norm_lt_of_mem_intrinsicShortLoopClosure g hEnorm p hloc hR ρ hρ hS ha

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
