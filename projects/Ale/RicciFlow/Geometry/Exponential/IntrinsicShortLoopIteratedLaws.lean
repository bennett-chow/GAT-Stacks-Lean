/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopCommutatorRelation

/-! # Splitting actual iterated commutator chains

These laws concatenate and split the existing finite relation. They do not
change any constituent commutator or its radius margin.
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

/-- Split an actual iterated commutator at any finite depth, retaining the
same intermediate endpoint and every constituent operation budget. -/
theorem isIntrinsicShortLoopIteratedCommutator_add_iff
    (a b k : IntrinsicShortLoop g hEnorm p R) (n m : ℕ) :
    IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b (n + m) k ↔
      ∃ c : IntrinsicShortLoop g hEnorm p R,
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b n c ∧
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc c b m k := by
  induction m generalizing k with
  | zero =>
    change IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b n k ↔
      ∃ c, IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b n c ∧ k = c
    constructor
    · intro hk
      exact ⟨k, hk, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact hc
  | succ m ih =>
    change (∃ z, IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b (n + m) z ∧
      IsIntrinsicShortLoopCommutator g hEnorm p hloc z b k) ↔
      ∃ c, IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b n c ∧
        ∃ z, IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc c b m z ∧
          IsIntrinsicShortLoopCommutator g hEnorm p hloc z b k
    constructor
    · rintro ⟨z, hz, hzk⟩
      obtain ⟨c, hc, hcz⟩ := (ih z).mp hz
      exact ⟨c, hc, z, hcz, hzk⟩
    · rintro ⟨c, hc, z, hcz, hzk⟩
      exact ⟨z, (ih z).mpr ⟨c, hc, hcz⟩, hzk⟩

/-- Split off the first actual commutator, so an existing nilpotence bound on
its endpoint can be applied to the remaining chain. -/
theorem isIntrinsicShortLoopIteratedCommutator_succ_iff
    (a b k : IntrinsicShortLoop g hEnorm p R) (n : ℕ) :
    IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc a b (n + 1) k ↔
      ∃ c : IntrinsicShortLoop g hEnorm p R,
        IsIntrinsicShortLoopCommutator g hEnorm p hloc a b c ∧
        IsIntrinsicShortLoopIteratedCommutator g hEnorm p hloc c b n k := by
  rw [Nat.add_comm n 1, isIntrinsicShortLoopIteratedCommutator_add_iff]
  constructor
  · rintro ⟨c, ⟨z, rfl, hac⟩, hck⟩
    exact ⟨c, hac, hck⟩
  · rintro ⟨c, hac, hck⟩
    exact ⟨c, ⟨a, rfl, hac⟩, hck⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
