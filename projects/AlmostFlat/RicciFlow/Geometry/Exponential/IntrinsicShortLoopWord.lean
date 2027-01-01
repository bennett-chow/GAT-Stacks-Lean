/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopInverseLaws

/-! # Actual finite words with a prescribed length budget

This finite-word calculus keeps the sum of launch lengths explicit. It gives
bounded reassociation and cancellation, without asserting a uniform bound on
the algebraic word length of a generated endpoint.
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

/-- Apply the actual local deck maps in the order of a finite word. -/
def intrinsicShortLoopWordEval : List (IntrinsicShortLoop g hEnorm p R) → E → E
  | [], x => x
  | a :: l, x => intrinsicShortLoopDeck g hEnorm p hloc a
      (intrinsicShortLoopWordEval l x)

/-- Concatenation is literal composition of the actual deck-word functions. -/
theorem intrinsicShortLoopWordEval_append
    (l r : List (IntrinsicShortLoop g hEnorm p R)) (x : E) :
    intrinsicShortLoopWordEval g hEnorm p hloc (l ++ r) x =
      intrinsicShortLoopWordEval g hEnorm p hloc l
        (intrinsicShortLoopWordEval g hEnorm p hloc r x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, intrinsicShortLoopWordEval, ih]

/-- A valid total length budget keeps every intermediate deck evaluation in
its geometric domain and preserves the actual exponential projection. -/
theorem intrinsicShortLoopWordEval_control
    (l : List (IntrinsicShortLoop g hEnorm p R)) {x : E}
    (hbudget : (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum + ‖x‖ < R) :
    ‖intrinsicShortLoopWordEval g hEnorm p hloc l x‖ ≤
        (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum + ‖x‖ ∧
      intrinsicFramedExp g hEnorm p (intrinsicShortLoopWordEval g hEnorm p hloc l x) =
        intrinsicFramedExp g hEnorm p x := by
  induction l with
  | nil => exact ⟨by simp [intrinsicShortLoopWordEval], rfl⟩
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at hbudget ⊢
    have htail : (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum + ‖x‖ < R := by
      linarith [norm_nonneg (a : E)]
    obtain ⟨hn, hp⟩ := ih htail
    have hhead : ‖(a : E)‖ + ‖intrinsicShortLoopWordEval g hEnorm p hloc l x‖ < R := by
      linarith
    exact ⟨(intrinsicShortLoopDeck_norm_le g hEnorm p hloc a hhead).trans (by linarith),
      (intrinsicShortLoopDeck_proj g hEnorm p hloc a hhead).trans hp⟩

/-- An actual finite product endpoint with its precise admissible total budget. -/
def intrinsicShortLoopWord (l : List (IntrinsicShortLoop g hEnorm p R))
    (hbudget : (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum < R) :
    IntrinsicShortLoop g hEnorm p R :=
  ⟨intrinsicShortLoopWordEval g hEnorm p hloc l 0,
    ((intrinsicShortLoopWordEval_control g hEnorm p hloc l
      (by simpa only [norm_zero, add_zero] using hbudget)).1.trans_lt (by
        simpa only [norm_zero, add_zero] using hbudget)),
    (intrinsicShortLoopWordEval_control g hEnorm p hloc l
      (by simpa only [norm_zero, add_zero] using hbudget)).2.trans
      (intrinsicFrame_zero g hEnorm p)⟩

/-- The finite product endpoint has norm at most the sum of its launch lengths. -/
theorem intrinsicShortLoopWord_norm_le (l : List (IntrinsicShortLoop g hEnorm p R))
    (hbudget : (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum < R) :
    ‖(intrinsicShortLoopWord g hEnorm p hloc l hbudget : E)‖ ≤
      (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum := by
  change ‖intrinsicShortLoopWordEval g hEnorm p hloc l 0‖ ≤ _
  simpa only [norm_zero, add_zero] using
    (intrinsicShortLoopWordEval_control g hEnorm p hloc l
      (x := 0) (by simpa only [norm_zero, add_zero] using hbudget)).1

/-- The deck map of the actual word endpoint agrees with the full deck word
on the remaining total budget ball. This is bounded reassociation. -/
theorem intrinsicShortLoopDeck_word (l : List (IntrinsicShortLoop g hEnorm p R))
    (hbudget : (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum < R) {x : E}
    (hx : (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum + ‖x‖ < R) :
    intrinsicShortLoopDeck g hEnorm p hloc
      (intrinsicShortLoopWord g hEnorm p hloc l hbudget) x =
      intrinsicShortLoopWordEval g hEnorm p hloc l x := by
  induction l with
  | nil =>
    have hR : 0 < R := by simpa using hbudget
    change intrinsicShortLoopDeck g hEnorm p hloc
      (intrinsicShortLoopUnit g hEnorm p hR) x = x
    exact intrinsicShortLoopDeck_unit g hEnorm p hloc hR (by simpa using hx)
  | cons a l ih =>
    have ht : (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum < R := by
      simp only [List.map_cons, List.sum_cons] at hbudget
      linarith [norm_nonneg (a : E)]
    let c := intrinsicShortLoopWord g hEnorm p hloc l ht
    have hcn := intrinsicShortLoopWord_norm_le g hEnorm p hloc l ht
    change ‖(c : E)‖ ≤ _ at hcn
    have hac : ‖(a : E)‖ + ‖(c : E)‖ < R := by
      simp only [List.map_cons, List.sum_cons] at hbudget
      linarith
    have heq : intrinsicShortLoopWord g hEnorm p hloc (a :: l) hbudget =
        intrinsicShortLoopMul g hEnorm p hloc a c hac := rfl
    rw [heq]
    have hball : x ∈ Metric.ball (0 : E) (R - (‖(a : E)‖ + ‖(c : E)‖)) := by
      simp only [Metric.mem_ball, dist_zero_right]
      simp only [List.map_cons, List.sum_cons] at hx
      linarith
    rw [← intrinsicShortLoopDeck_mul g hEnorm p hloc a c hac hball]
    change intrinsicShortLoopDeck g hEnorm p hloc a
      (intrinsicShortLoopDeck g hEnorm p hloc c x) = _
    rw [ih ht (by
      simp only [List.map_cons, List.sum_cons] at hx
      linarith [norm_nonneg (a : E)])]
    rfl

/-- Adjacent actual inverse factors cancel in any finite deck word whose
full launch-length budget is valid. -/
theorem intrinsicShortLoopWordEval_cancel
    (l r : List (IntrinsicShortLoop g hEnorm p R))
    (a ai : IntrinsicShortLoop g hEnorm p R)
    (ha : intrinsicShortLoopDeck g hEnorm p hloc a ai = 0) {x : E}
    (hbudget : (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum +
      ‖(a : E)‖ + ‖(ai : E)‖ +
      (r.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum + ‖x‖ < R) :
    intrinsicShortLoopWordEval g hEnorm p hloc (l ++ a :: ai :: r) x =
      intrinsicShortLoopWordEval g hEnorm p hloc (l ++ r) x := by
  have hl : 0 ≤ (l.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum :=
    List.sum_nonneg (by intro z hz; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hz; exact norm_nonneg _)
  have hr : (r.map (fun a : IntrinsicShortLoop g hEnorm p R => ‖(a : E)‖)).sum + ‖x‖ < R := by
    linarith [norm_nonneg (a : E), norm_nonneg (ai : E)]
  have hn := (intrinsicShortLoopWordEval_control g hEnorm p hloc r hr).1
  rw [intrinsicShortLoopWordEval_append, intrinsicShortLoopWordEval_append]
  simp only [intrinsicShortLoopWordEval]
  rw [intrinsicShortLoopDeck_inverse_comp g hEnorm p hloc ai a ha (by linarith)]

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
