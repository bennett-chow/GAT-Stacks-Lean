/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorWord
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopReverse

/-! # The bounded actual commutator-of-product identity

The identity `[y,a*b]=[y,a]*([a,[y,b]]*[y,b])` is proved by actual finite
word reassociation and adjacent inverse cancellation, on an explicit radius
budget. No global group law or algebraic word-length bound is assumed.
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

/-- The actual commutator of a product expands into the three actual
commutators used in length-controlled induction. The fixed generous budget
covers every finite reassociation and cancellation in the proof. -/
theorem intrinsicShortLoop_commutator_mul
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hbudget : 20 * ρ < R)
    (a b y c d e f : IntrinsicShortLoop g hEnorm p R)
    (ha : ‖(a : E)‖ ≤ ρ) (hb : ‖(b : E)‖ ≤ ρ) (hy : ‖(y : E)‖ ≤ ρ)
    (hd : ‖(d : E)‖ ≤ ρ) (he : ‖(e : E)‖ ≤ ρ)
    (hab : ‖(a : E)‖ + ‖(b : E)‖ < R)
    (hc : IsIntrinsicShortLoopCommutator g hEnorm p hloc y a c)
    (hdyb : IsIntrinsicShortLoopCommutator g hEnorm p hloc y b d)
    (head : IsIntrinsicShortLoopCommutator g hEnorm p hloc a d e)
    (hf : IsIntrinsicShortLoopCommutator g hEnorm p hloc y
      (intrinsicShortLoopMul g hEnorm p hloc a b hab) f) :
    (f : E) = intrinsicShortLoopDeck g hEnorm p hloc c
      (intrinsicShortLoopDeck g hEnorm p hloc e d) := by
  let D := intrinsicShortLoopDeck g hEnorm p hloc
  let W := intrinsicShortLoopWordEval g hEnorm p hloc
  let t := intrinsicShortLoopMul g hEnorm p hloc a b hab
  have htn := intrinsicShortLoopMul_norm_le g hEnorm p hloc a b hab
  change ‖(t : E)‖ ≤ _ at htn
  obtain ⟨ai, hai, _, haai, haia⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc a (by linarith)
  obtain ⟨bi, hbi, _, hbbi, hbib⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc b (by linarith)
  obtain ⟨yi, hyi, _, hyyi, hyiy⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc y (by linarith)
  obtain ⟨di, hdi, _, hddi, hdid⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc d (by linarith)
  obtain ⟨ti, hti, _, htti, htit⟩ := exists_intrinsicShortLoop_inverse_eq_norm
    g hEnorm p hloc t (by linarith)
  have hinvprod := intrinsicShortLoopMul_inverse g hEnorm p hloc a b ai bi ti hai.le hbi.le
    (hti.le.trans htn) haia hbib hab htti (by linarith)
  have htiV : D bi ai = (ti : E) := congrArg Subtype.val hinvprod
  have hedn : ‖D e d‖ ≤ 2 * ρ :=
    (intrinsicShortLoopDeck_norm_le g hEnorm p hloc e (by linarith)).trans (by linarith)
  have hrhs : D c (D e d) = W [y, a, yi, ai, a, d, ai, di, d] 0 := by
    have hcword := hc.deck_eq_word g hEnorm p hloc yi ai hyi hai hyiy haia
      (x := D e d) (by linarith)
    have heword := head.deck_eq_word g hEnorm p hloc ai di hai hdi haia hdid
      (x := (d : E)) (by linarith)
    change D c (D e d) = _ at hcword
    rw [hcword]
    change W [y, a, yi, ai] (D e d) = _
    change D e (d : E) = W [a, d, ai, di] (d : E) at heword
    rw [heword]
    simp only [W, intrinsicShortLoopWordEval, intrinsicShortLoopDeck_zero]
  have hcancel1 : W [y, a, yi, ai, a, d, ai, di, d] 0 = W [y, a, yi, d, ai, di, d] 0 := by
    exact intrinsicShortLoopWordEval_cancel g hEnorm p hloc [y, a, yi] [d, ai, di, d]
      ai a haia (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          norm_zero, hai, hyi, hdi]
        linarith)
  have hcancel2 : W [y, a, yi, d, ai, di, d] 0 = W [y, a, yi, d, ai] 0 := by
    exact intrinsicShortLoopWordEval_cancel g hEnorm p hloc [y, a, yi, d, ai] []
      di d hdid (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          norm_zero, hai, hyi, hdi]
        linarith)
  have hexpand : W [y, a, yi, d, ai] 0 = W [y, a, yi, y, b, yi, bi, ai] 0 := by
    have hdword := hdyb.deck_eq_word g hEnorm p hloc yi bi hyi hbi hyiy hbib
      (x := (ai : E)) (by rw [hai]; linarith)
    simp only [W, intrinsicShortLoopWordEval, intrinsicShortLoopDeck_zero] at hdword ⊢
    rw [hdword]
  have hcancel3 : W [y, a, yi, y, b, yi, bi, ai] 0 = W [y, a, b, yi, bi, ai] 0 := by
    exact intrinsicShortLoopWordEval_cancel g hEnorm p hloc [y, a] [b, yi, bi, ai]
      yi y hyiy (by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          norm_zero, hai, hyi, hbi]
        linarith)
  have hleft : (f : E) = W [y, a, b, yi, bi, ai] 0 := by
    have hfword := hf.eq_word g hEnorm p hloc yi ti hyi hti hyiy htit
    change (f : E) = W [y, t, yi, ti] 0 at hfword
    have hyt : ‖D yi ti‖ ≤ ‖(y : E)‖ + ‖(t : E)‖ := by
      have hh := intrinsicShortLoopDeck_norm_le g hEnorm p hloc yi
        (x := (ti : E)) (by rw [hyi, hti]; linarith)
      simpa only [hyi, hti] using hh
    have hcomp := intrinsicShortLoopDeck_mul g hEnorm p hloc a b hab
      (show D yi ti ∈ Metric.ball (0 : E) (R - (‖(a : E)‖ + ‖(b : E)‖)) by
        simp only [Metric.mem_ball, dist_zero_right]
        linarith)
    change D a (D b (D yi ti)) = D t (D yi ti) at hcomp
    rw [hfword]
    simp only [W, intrinsicShortLoopWordEval, intrinsicShortLoopDeck_zero]
    change D y (D t (D yi ti)) = _
    rw [← hcomp, ← htiV]
  exact hleft.trans (hrhs.trans (hcancel1.trans (hcancel2.trans
    (hexpand.trans hcancel3)))).symm

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
