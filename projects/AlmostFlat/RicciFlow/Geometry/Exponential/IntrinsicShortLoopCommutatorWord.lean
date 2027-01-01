/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorRelation
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopWord

/-! # Actual commutators as bounded deck words

Exact inverse uniqueness identifies any valid chosen inverse endpoints with
those in the commutator relation. The same actual four-leg word represents its
deck map throughout the remaining length budget.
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

/-- A commutator is represented by its literal four-leg deck word, for any
valid equal-length inverse witnesses. -/
theorem IsIntrinsicShortLoopCommutator.eq_word
    {a b k : IntrinsicShortLoop g hEnorm p R}
    (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc a b k)
    (ai bi : IntrinsicShortLoop g hEnorm p R)
    (hai : ‖(ai : E)‖ = ‖(a : E)‖) (hbi : ‖(bi : E)‖ = ‖(b : E)‖)
    (hia : intrinsicShortLoopDeck g hEnorm p hloc ai a = 0)
    (hib : intrinsicShortLoopDeck g hEnorm p hloc bi b = 0) :
    (k : E) = intrinsicShortLoopWordEval g hEnorm p hloc [a, b, ai, bi] 0 := by
  obtain ⟨hab, hbudget, aj, bj, haj, hbj, hl, _, hbl, _, hk⟩ := hk
  have hja : ai = aj := intrinsicShortLoop_inverse_eq g hEnorm p hloc a aj ai hl hia (by
    rw [hai, haj]
    linarith [norm_nonneg (b : E)])
  have hjb : bi = bj := intrinsicShortLoop_inverse_eq g hEnorm p hloc b bj bi hbl hib (by
    rw [hbi, hbj]
    linarith [norm_nonneg (a : E)])
  rw [← hja, ← hjb] at hk
  have hi : ‖(ai : E)‖ + ‖(bi : E)‖ < R := by rwa [hai, hbi]
  have hn := intrinsicShortLoopDeck_norm_le g hEnorm p hloc ai hi
  have hball : intrinsicShortLoopDeck g hEnorm p hloc ai bi ∈
      Metric.ball (0 : E) (R - (‖(a : E)‖ + ‖(b : E)‖)) := by
    simp only [Metric.mem_ball, dist_zero_right]
    rw [hai, hbi] at hn
    linarith [norm_nonneg (a : E), norm_nonneg (b : E)]
  rw [hk, ← intrinsicShortLoopDeck_mul g hEnorm p hloc a b hab hball]
  simp only [Function.comp_apply, intrinsicShortLoopWordEval, intrinsicShortLoopDeck_zero]

/-- The actual commutator's deck map agrees with the literal four-leg word on
the remaining total launch-length budget ball. -/
theorem IsIntrinsicShortLoopCommutator.deck_eq_word
    {a b k : IntrinsicShortLoop g hEnorm p R}
    (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc a b k)
    (ai bi : IntrinsicShortLoop g hEnorm p R)
    (hai : ‖(ai : E)‖ = ‖(a : E)‖) (hbi : ‖(bi : E)‖ = ‖(b : E)‖)
    (hia : intrinsicShortLoopDeck g hEnorm p hloc ai a = 0)
    (hib : intrinsicShortLoopDeck g hEnorm p hloc bi b = 0)
    {x : E} (hx : 2 * (‖(a : E)‖ + ‖(b : E)‖) + ‖x‖ < R) :
    intrinsicShortLoopDeck g hEnorm p hloc k x =
      intrinsicShortLoopWordEval g hEnorm p hloc [a, b, ai, bi] x := by
  let l := [a, b, ai, bi]
  have hsum : (l.map (fun c : IntrinsicShortLoop g hEnorm p R => ‖(c : E)‖)).sum =
      2 * (‖(a : E)‖ + ‖(b : E)‖) := by
    simp only [l, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hai, hbi]
    ring
  have ht : (l.map (fun c : IntrinsicShortLoop g hEnorm p R => ‖(c : E)‖)).sum < R := by
    rw [hsum]
    linarith [norm_nonneg x]
  have heq : k = intrinsicShortLoopWord g hEnorm p hloc l ht :=
    Subtype.ext (hk.eq_word g hEnorm p hloc ai bi hai hbi hia hib)
  rw [heq]
  exact intrinsicShortLoopDeck_word g hEnorm p hloc l ht (by rwa [hsum])

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
