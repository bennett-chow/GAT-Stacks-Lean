/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorWord
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopReverse

/-! # Length and inverse laws for actual commutators

Interchanging the two arguments gives the actual equal-length two-sided inverse
endpoint, by bounded word cancellation and exact local inverse uniqueness.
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

/-- The actual four-leg commutator has length at most twice the sum of its
input lengths. This bound needs no curvature or rotation smallness. -/
theorem IsIntrinsicShortLoopCommutator.norm_le
    {a b k : IntrinsicShortLoop g hEnorm p R}
    (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc a b k) :
    ‖(k : E)‖ ≤ 2 * (‖(a : E)‖ + ‖(b : E)‖) := by
  obtain ⟨hab, hbudget, ai, bi, hai, hbi, _, _, _, _, hk⟩ := hk
  have hi : ‖(ai : E)‖ + ‖(bi : E)‖ < R := by rwa [hai, hbi]
  have hn := intrinsicShortLoopDeck_norm_le g hEnorm p hloc ai hi
  rw [hai, hbi] at hn
  have hc := intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  rw [hk]
  exact (intrinsicShortLoopDeck_norm_le g hEnorm p hloc
    (intrinsicShortLoopMul g hEnorm p hloc a b hab)
    (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])).trans (by linarith)

/-- Swapping the arguments of an actual commutator gives its actual
same-length two-sided inverse, on a common bounded-word domain. -/
theorem IsIntrinsicShortLoopCommutator.swap_inverse
    {a b k l : IntrinsicShortLoop g hEnorm p R}
    (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc a b k)
    (hl : IsIntrinsicShortLoopCommutator g hEnorm p hloc b a l)
    (hbudget : 6 * (‖(a : E)‖ + ‖(b : E)‖) < R) :
    ‖(l : E)‖ = ‖(k : E)‖ ∧
      intrinsicShortLoopDeck g hEnorm p hloc k l = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc l k = 0 := by
  let D := intrinsicShortLoopDeck g hEnorm p hloc
  let W := intrinsicShortLoopWordEval g hEnorm p hloc
  have hzero (a b k l : IntrinsicShortLoop g hEnorm p R)
      (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc a b k)
      (hl : IsIntrinsicShortLoopCommutator g hEnorm p hloc b a l)
      (hbudget : 6 * (‖(a : E)‖ + ‖(b : E)‖) < R) : D k l = 0 := by
    obtain ⟨ai, hai, _, haai, haia⟩ := exists_intrinsicShortLoop_inverse_eq_norm
      g hEnorm p hloc a (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    obtain ⟨bi, hbi, _, hbbi, hbib⟩ := exists_intrinsicShortLoop_inverse_eq_norm
      g hEnorm p hloc b (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    have hln := hl.norm_le g hEnorm p hloc
    have hkw := hk.deck_eq_word g hEnorm p hloc ai bi hai hbi haia hbib
      (x := (l : E)) (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    have hlw := hl.eq_word g hEnorm p hloc bi ai hbi hai hbib haia
    have hexpand : D k l = W [a, b, ai, bi, b, a, bi, ai] 0 := by
      change D k l = W [a, b, ai, bi] (l : E) at hkw
      rw [hkw, hlw]
      rfl
    have hc1 : W [a, b, ai, bi, b, a, bi, ai] 0 = W [a, b, ai, a, bi, ai] 0 := by
      exact intrinsicShortLoopWordEval_cancel g hEnorm p hloc [a, b, ai] [a, bi, ai]
        bi b hbib (by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            norm_zero, hai, hbi]
          linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    have hc2 : W [a, b, ai, a, bi, ai] 0 = W [a, b, bi, ai] 0 := by
      exact intrinsicShortLoopWordEval_cancel g hEnorm p hloc [a, b] [bi, ai]
        ai a haia (by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            norm_zero, hai, hbi]
          linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    have hc3 : W [a, b, bi, ai] 0 = W [a, ai] 0 := by
      exact intrinsicShortLoopWordEval_cancel g hEnorm p hloc [a] [ai]
        b bi hbbi (by
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            norm_zero, hai, hbi]
          linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
    have hc4 : W [a, ai] 0 = 0 := by
      simp only [W, intrinsicShortLoopWordEval, intrinsicShortLoopDeck_zero]
      exact haai
    exact hexpand.trans (hc1.trans (hc2.trans (hc3.trans hc4)))
  have hkl := hzero a b k l hk hl hbudget
  have hlk := hzero b a l k hl hk (by linarith)
  have hkn := hk.norm_le g hEnorm p hloc
  have hln := hl.norm_le g hEnorm p hloc
  obtain ⟨ki, hki, _, _, hkik⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc k (by linarith [norm_nonneg (a : E), norm_nonneg (b : E)])
  have heq : ki = l := intrinsicShortLoop_inverse_eq g hEnorm p hloc k l ki hkl hkik (by
    rw [hki]
    linarith)
  exact ⟨heq ▸ hki, hkl, hlk⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
