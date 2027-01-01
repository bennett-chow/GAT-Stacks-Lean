import Continuation.KirbySiebenmannProjectiveFrames.Pullback

/-! Nonzero generators along any continuous map into the original projective total space. -/
noncomputable section
open Bundle TopologicalSpace
open scoped Bundle LinearAlgebra.Projectivization
namespace Smoothability.RealProjectiveBundle
variable {A B F : Type} [TopologicalSpace A] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type) [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] (g : C(A, B))

attribute [local instance] projectivePullbackGroup pullbackContinuousConstSMul

theorem exists_local_line_generator_along (l : ∀ x : A, ℙ ℝ (E (g x)))
    (hl : Continuous (fun x => (⟨g x, l x⟩ : TotalSpace (ℙ ℝ F) (fun b => ℙ ℝ (E b)))))
    (p : A) : ∃ (U : Opens A), p ∈ U ∧ ∃ v : ∀ x : U, E (g x.val),
      Continuous (fun x : U => (⟨g x.val, v x⟩ : TotalSpace F E)) ∧
      ∀ x : U, ∃ h : v x ≠ 0, Projectivization.mk ℝ (v x) h = l x.val := by
  have h := (continuous_projective_pullback_section_iff (F := F) E g l).mpr hl
  obtain ⟨U, hp, v, hv, he⟩ := exists_local_line_generator (F := F) ((g : A → B) *ᵖ E) l h p
  exact ⟨U, hp, v, (Pullback.continuous_lift F E g).comp hv, he⟩

end Smoothability.RealProjectiveBundle
