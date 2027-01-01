/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopInverseLaws

/-! # Relations for actual restricted commutators

These are graphs of actual partial operations, with all four inverse equations
and a valid common radius budget. Iteration does not assert a global group.
The endpoint of each relation is unique whenever it exists.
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

/-- The actual four-leg endpoint `a*b*a⁻¹*b⁻¹` on a valid common domain.
The factor-three margin ensures all four legs lie in their local deck domains. -/
def IsIntrinsicShortLoopCommutator (a b k : IntrinsicShortLoop g hEnorm p R) : Prop :=
  ∃ hab : ‖(a : E)‖ + ‖(b : E)‖ < R,
    3 * (‖(a : E)‖ + ‖(b : E)‖) < R ∧
    ∃ ai bi : IntrinsicShortLoop g hEnorm p R,
      ‖(ai : E)‖ = ‖(a : E)‖ ∧ ‖(bi : E)‖ = ‖(b : E)‖ ∧
      intrinsicShortLoopDeck g hEnorm p hloc a ai = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc ai a = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc b bi = 0 ∧
      intrinsicShortLoopDeck g hEnorm p hloc bi b = 0 ∧
      (k : E) = intrinsicShortLoopDeck g hEnorm p hloc
        (intrinsicShortLoopMul g hEnorm p hloc a b hab)
        (intrinsicShortLoopDeck g hEnorm p hloc ai bi)

/-- The actual commutator endpoint is independent of its valid inverse witnesses. -/
theorem IsIntrinsicShortLoopCommutator.unique
    {a b k l : IntrinsicShortLoop g hEnorm p R}
    (hk : IsIntrinsicShortLoopCommutator g hEnorm p hloc a b k)
    (hl : IsIntrinsicShortLoopCommutator g hEnorm p hloc a b l) : k = l := by
  obtain ⟨hab, hbudget, ai, bi, hai, hbi, hla, _, hlb, _, hk⟩ := hk
  obtain ⟨hab', _, aj, bj, haj, hbj, _, hra, _, hrb, hl⟩ := hl
  have hia : aj = ai := intrinsicShortLoop_inverse_eq g hEnorm p hloc a ai aj hla hra (by
    rw [hai, haj]
    linarith [norm_nonneg (b : E)])
  have hib : bj = bi := intrinsicShortLoop_inverse_eq g hEnorm p hloc b bi bj hlb hrb (by
    rw [hbi, hbj]
    linarith [norm_nonneg (a : E)])
  apply Subtype.ext
  rw [hia, hib] at hl
  exact hk.trans hl.symm

/-- Iteration of the actual restricted commutator with the second argument fixed.
At depth zero the endpoint is the original loop. Every successor includes its
own actual four-leg witnesses and its own operation budget. -/
def IsIntrinsicShortLoopIteratedCommutator
    (a b : IntrinsicShortLoop g hEnorm p R) : ℕ → IntrinsicShortLoop g hEnorm p R → Prop
  | 0, k => k = a
  | n + 1, k => ∃ c : IntrinsicShortLoop g hEnorm p R,
      IsIntrinsicShortLoopIteratedCommutator a b n c ∧
        IsIntrinsicShortLoopCommutator g hEnorm p hloc c b k

/-- Every depth of the actual iterated-commutator relation has at most one endpoint. -/
theorem IsIntrinsicShortLoopIteratedCommutator.unique
    {a b k l : IntrinsicShortLoop g hEnorm p R} {n : ℕ}
    (hk : IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b n k)
    (hl : IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b n l) : k = l := by
  induction n generalizing k l with
  | zero => exact hk.trans hl.symm
  | succ n ih =>
    obtain ⟨c, hc, hck⟩ := hk
    obtain ⟨d, hd, hdl⟩ := hl
    have heq : c = d := ih hc hd
    rw [← heq] at hdl
    exact hck.unique g hEnorm p hloc hdl

/-- A sequence whose steps are actual commutators realizes every finite depth
of the canonical endpoint relation. -/
theorem IsIntrinsicShortLoopIteratedCommutator.of_sequence
    (u : ℕ → IntrinsicShortLoop g hEnorm p R) (b : IntrinsicShortLoop g hEnorm p R)
    (hstep : ∀ n, IsIntrinsicShortLoopCommutator g hEnorm p hloc (u n) b (u (n + 1)))
    (n : ℕ) : IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc (u 0) b n (u n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨u n, ih, hstep n⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
