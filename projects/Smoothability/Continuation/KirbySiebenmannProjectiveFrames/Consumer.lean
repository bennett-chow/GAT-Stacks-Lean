import Continuation.KirbySiebenmannProjectiveFrames.All

/-! Local lifts of a family of lines at an arbitrary point of an arbitrary parameter space. -/
noncomputable section
open Bundle Set TopologicalSpace
open scoped Bundle LinearAlgebra.Projectivization
open Smoothability.RealProjectiveBundle
variable {A B F : Type} [TopologicalSpace A] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace ℝ F] (E : B → Type) [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, TopologicalSpace (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

example (g : C(A, B)) (l : ∀ x : A, ℙ ℝ (E (g x)))
    (hl : Continuous (fun x => (⟨g x, l x⟩ : TotalSpace (ℙ ℝ F) (fun b => ℙ ℝ (E b)))))
    (p : A) : ∃ (U : Opens A), p ∈ U ∧ ∃ v : ∀ x : U, E (g x.val),
      Continuous (fun x : U => (⟨g x.val, v x⟩ : TotalSpace F E)) ∧
      ∀ x : U, Submodule.span ℝ {v x} = (l x.val).submodule := by
  obtain ⟨U, hp, v, hv, he⟩ := exists_local_line_generator_along (F := F) E g l hl p
  exact ⟨U, hp, v, hv, fun x => congrArg Projectivization.submodule (he x).choose_spec⟩
