/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopClosure
import RicciFlow.Order.Closure.FiniteGreedy

/-! # Greedy generation of an actual bounded short-loop set

The finite carrier is constructed from the actual local exponential fiber,
not supplied as a finiteness assumption. The generated object is the
radius-controlled closure; the list retains exact prefix minimality and
nondecreasing weights. No nilpotence is asserted.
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

/-- Every set of actual loops below a cutoff with strict chart margin has a
nonrepeating, nondecreasing greedy list generating the same radius-controlled
closure. The constant loop is automatically omitted from the list. -/
theorem exists_intrinsicShortLoop_greedy_list (hρ : 0 < ρ) (hρR : ρ < R)
    (S : Set (IntrinsicShortLoop g hEnorm p R)) (hS : ∀ a ∈ S, ‖(a : E)‖ < ρ)
    (w : IntrinsicShortLoop g hEnorm p R → ℝ) :
    let C := intrinsicShortLoopClosure g hEnorm p hloc hR ρ
    ∃ l : List (IntrinsicShortLoop g hEnorm p R), l.Nodup ∧
      l.Pairwise (fun a b => w a ≤ w b) ∧ (∀ a ∈ l, a ∈ S ∧ (a : E) ≠ 0) ∧
      C S = C {a | a ∈ l} ∧
      ∀ pre a post, l = pre ++ a :: post →
        a ∉ C {b | b ∈ pre} ∧ ∀ b ∈ S, b ∉ C {c | c ∈ pre} → w a ≤ w b := by
  classical
  dsimp only
  let C := intrinsicShortLoopClosure g hEnorm p hloc hR ρ
  have hf : S.Finite :=
    (finite_intrinsicShortLoopClosure g hEnorm p hloc hR ρ hρ hρR hS).subset (C.le_closure S)
  obtain ⟨l, hn, hp, hm, hs, hg⟩ := C.exists_finite_greedy_list hf.toFinset w
  have hmem (a : IntrinsicShortLoop g hEnorm p R) (ha : a ∈ l) : a ∈ S :=
    hf.mem_toFinset.mp (hm a ha)
  have hgreedy : ∀ pre a post, l = pre ++ a :: post →
      a ∉ C {b | b ∈ pre} ∧ ∀ b ∈ S, b ∉ C {c | c ∈ pre} → w a ≤ w b := by
    simpa only [hf.mem_toFinset] using hg
  have hzero (a : IntrinsicShortLoop g hEnorm p R) (ha : a ∈ l) : (a : E) ≠ 0 := by
    obtain ⟨pre, post, heq⟩ := List.mem_iff_append.mp ha
    intro haz
    have hau : a = intrinsicShortLoopUnit g hEnorm p hR := Subtype.ext haz
    have hh := (hgreedy pre a post heq).1
    rw [hau] at hh
    exact hh (intrinsicShortLoopUnit_mem_closure g hEnorm p hloc hR ρ _)
  refine ⟨l, hn, hp, fun a ha => ⟨hmem a ha, hzero a ha⟩, ?_, hgreedy⟩
  change C S = C {a | a ∈ l}
  apply le_antisymm
  · apply C.closure_min _ (C.isClosed_closure _)
    simpa only [hf.coe_toFinset] using hs
  · exact C.monotone hmem

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
