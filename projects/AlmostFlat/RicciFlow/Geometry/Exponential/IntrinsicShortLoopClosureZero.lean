/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClosureInduction
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorWord
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopReverse

/-! # The zero level of actual short-loop generation

The empty controlled closure contains only the constant loop. Actual
commutators with that loop have zero endpoint in both argument positions.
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

/-- The radius-controlled closure of no generators is exactly the constant
loop, even when the output cutoff itself is nonpositive. -/
theorem mem_intrinsicShortLoopClosure_empty_iff
    (a : IntrinsicShortLoop g hEnorm p R) :
    a ∈ intrinsicShortLoopClosure g hEnorm p hloc hR ρ ∅ ↔
      a = intrinsicShortLoopUnit g hEnorm p hR := by
  constructor
  · intro ha
    apply intrinsicShortLoopClosure_induction g hEnorm p hloc hR ρ
      (P := fun a => a = intrinsicShortLoopUnit g hEnorm p hR) rfl
      (by intro a ha; exact False.elim ha) ?_ ?_ ha
    · intro a b _ hunit _ _ hl _
      rw [hunit] at hl
      have hb : (b : E) ∈ Metric.ball (0 : E) R := by
        simpa only [Metric.mem_ball, dist_zero_right] using b.property.1
      rw [intrinsicShortLoopDeck_unit g hEnorm p hloc hR hb] at hl
      exact Subtype.ext hl
    · intro a b hab _ ha _ hb _
      subst a
      subst b
      exact intrinsicShortLoopUnit_mul g hEnorm p hloc hR _
  · rintro rfl
    exact intrinsicShortLoopUnit_mem_closure g hEnorm p hloc hR ρ ∅

/-- An actual commutator whose first argument is the constant loop has zero
endpoint; the relation's own budget validates every cancellation. -/
theorem IsIntrinsicShortLoopCommutator.eq_zero_of_unit_left
    {b k : IntrinsicShortLoop g hEnorm p R}
    (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc
      (intrinsicShortLoopUnit g hEnorm p hR) b k) : (k : E) = 0 := by
  let z := intrinsicShortLoopUnit g hEnorm p hR
  have hn : ‖(z : E)‖ = 0 := norm_zero
  have hkcopy := hk
  obtain ⟨_, hbudget, _⟩ := hkcopy
  change 3 * (‖(z : E)‖ + ‖(b : E)‖) < R at hbudget
  rw [hn, zero_add] at hbudget
  obtain ⟨bi, hbi, _, hbbi, hbib⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc b (by linarith [norm_nonneg (b : E)])
  have hzz : intrinsicShortLoopDeck g hEnorm p hloc z z = 0 :=
    intrinsicShortLoopDeck_zero g hEnorm p hloc z
  have hword := hk.eq_word g hEnorm p hloc z bi rfl hbi hzz hbib
  have hunit (v : E) (hv : ‖v‖ < R) : intrinsicShortLoopDeck g hEnorm p hloc z v = v :=
    intrinsicShortLoopDeck_unit g hEnorm p hloc hR (by
      simpa only [Metric.mem_ball, dist_zero_right] using hv)
  rw [hword]
  simp only [intrinsicShortLoopWordEval, intrinsicShortLoopDeck_zero]
  rw [hunit bi bi.property.1, hbbi, hunit 0 (by simpa only [norm_zero] using hR)]

/-- An actual commutator whose second argument is the constant loop has zero
endpoint on the same actual partial-operation relation. -/
theorem IsIntrinsicShortLoopCommutator.eq_zero_of_unit_right
    {a k : IntrinsicShortLoop g hEnorm p R}
    (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc a
      (intrinsicShortLoopUnit g hEnorm p hR) k) : (k : E) = 0 := by
  let z := intrinsicShortLoopUnit g hEnorm p hR
  have hn : ‖(z : E)‖ = 0 := norm_zero
  have hkcopy := hk
  obtain ⟨_, hbudget, _⟩ := hkcopy
  change 3 * (‖(a : E)‖ + ‖(z : E)‖) < R at hbudget
  rw [hn, add_zero] at hbudget
  obtain ⟨ai, hai, _, haai, haia⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc a (by linarith [norm_nonneg (a : E)])
  have hzz : intrinsicShortLoopDeck g hEnorm p hloc z z = 0 :=
    intrinsicShortLoopDeck_zero g hEnorm p hloc z
  have hword := hk.eq_word g hEnorm p hloc ai z hai rfl haia hzz
  have hunit : intrinsicShortLoopDeck g hEnorm p hloc z ai = ai :=
    intrinsicShortLoopDeck_unit g hEnorm p hloc hR (by
      simpa only [Metric.mem_ball, dist_zero_right] using ai.property.1)
  rw [hword]
  simp only [intrinsicShortLoopWordEval, intrinsicShortLoopDeck_zero]
  change intrinsicShortLoopDeck g hEnorm p hloc a
    (intrinsicShortLoopDeck g hEnorm p hloc z
      (intrinsicShortLoopDeck g hEnorm p hloc ai 0)) = 0
  rw [intrinsicShortLoopDeck_zero, hunit]
  exact haai

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
