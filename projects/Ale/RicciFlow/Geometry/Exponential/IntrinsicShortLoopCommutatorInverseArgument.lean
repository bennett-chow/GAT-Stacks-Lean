/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorWord
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopReverse

/-! # Actual commutators with an inverse argument

The identity `[y,a⁻¹]=[a⁻¹,[a,y]]*[a,y]` is proved by bounded actual word
cancellation. It supplies the inverse-node step of controlled generation,
without treating that closure as a global normal subgroup.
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

/-- Replacing the second argument by its actual inverse expresses the
commutator as a product of two lower commutators, with all domains controlled. -/
theorem intrinsicShortLoop_commutator_inverse_argument
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hbudget : 20 * ρ < R)
    (a ai y k j l : IntrinsicShortLoop g hEnorm p R)
    (ha : ‖(a : E)‖ ≤ ρ) (hy : ‖(y : E)‖ ≤ ρ) (hklen : ‖(k : E)‖ ≤ ρ)
    (hai : ‖(ai : E)‖ = ‖(a : E)‖)
    (haai : intrinsicShortLoopDeck g hEnorm p hloc a ai = 0)
    (haia : intrinsicShortLoopDeck g hEnorm p hloc ai a = 0)
    (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc a y k)
    (hj : IsIntrinsicShortLoopCommutator g hEnorm p hloc ai k j)
    (hl : IsIntrinsicShortLoopCommutator g hEnorm p hloc y ai l) :
    (l : E) = intrinsicShortLoopDeck g hEnorm p hloc j k := by
  let D := intrinsicShortLoopDeck g hEnorm p hloc
  let W := intrinsicShortLoopWordEval g hEnorm p hloc
  obtain ⟨yi, hyi, _, _, hyiy⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc y (by linarith)
  obtain ⟨ki, hki, _, _, hkik⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc k (by linarith)
  have hjword := hj.deck_eq_word g hEnorm p hloc a ki hai.symm hki haai hkik
    (x := (k : E)) (by rw [hai]; linarith)
  have hrhs : D j k = W [ai, k, a, ki, k] 0 := by
    change D j (k : E) = W [ai, k, a, ki] (k : E) at hjword
    rw [hjword]
    simp only [W, intrinsicShortLoopWordEval, intrinsicShortLoopDeck_zero]
  have hcancel1 : W [ai, k, a, ki, k] 0 = W [ai, k, a] 0 := by
    exact intrinsicShortLoopWordEval_cancel g hEnorm p hloc [ai, k, a] [] ki k hkik (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        norm_zero, hai, hki]
      linarith)
  have hexpand : W [ai, k, a] 0 = W [ai, a, y, ai, yi, a] 0 := by
    have hkword := hk.deck_eq_word g hEnorm p hloc ai yi hai hyi haia hyiy
      (x := (a : E)) (by linarith)
    simp only [W, intrinsicShortLoopWordEval, intrinsicShortLoopDeck_zero] at hkword ⊢
    rw [hkword]
  have hcancel2 : W [ai, a, y, ai, yi, a] 0 = W [y, ai, yi, a] 0 := by
    exact intrinsicShortLoopWordEval_cancel g hEnorm p hloc [] [y, ai, yi, a] ai a haia (by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        norm_zero, hai, hyi]
      linarith)
  have hlword := hl.eq_word g hEnorm p hloc yi a hyi hai.symm hyiy haai
  exact hlword.trans (hrhs.trans (hcancel1.trans (hexpand.trans hcancel2))).symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
