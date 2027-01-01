/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphField

/-! # A normalized row from the coordinate transitions -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {M X : Scheme.{u}}

/-- Ordinary projective coordinate transitions on the resolution.
The multiplicative identity is an equality of sections on the overlap. -/
def nativeDiscCoordinateCover {ι : Type*} (V : ι → M.Opens) (z : ∀ i, ι → Γ(M, V i)) :
    Prop :=
  (∀ m : M, ∃ i, m ∈ V i) ∧ (∀ i, z i i = 1) ∧
  (∀ i j, M.basicOpen (z i j) = V i ⊓ V j) ∧
  ∀ i k j,
    let a := M.presheaf.map (homOfLE (show V i ⊓ V k ≤ V i from inf_le_left)).op
    let b := M.presheaf.map (homOfLE (show V i ⊓ V k ≤ V k from inf_le_right)).op
    a (z i j) = a (z i k) * b (z k j)

/-- Extract a normalized rational row on the source once, including
the exact test for a coordinate patch to be nonempty. -/
def nativeDiscGraphCocycleContract (M : Scheme.{u}) [IsIntegral M] : Prop :=
  ∀ {ι : Type*} (V : ι → M.Opens) (z : ∀ i, ι → Γ(M, V i)), nativeDiscCoordinateCover V z →
    ∃ x : ι → M.functionField, (∃ i, x i = 1) ∧
      (∀ i, x i ≠ 0 ↔ Nonempty (V i)) ∧
      ∀ i [Nonempty (V i)] j, M.germToFunctionField (V i) (z i j) = x j / x i

private lemma generic_mem_chart [IsIntegral M] (U : M.Opens) (h : Nonempty U) :
    genericPoint M ∈ U :=
  ((genericPoint_spec M).mem_open_set_iff U.isOpen).mpr (by simpa using h)

/-- Evaluate one normalized chart at the generic point. Its overlap
identities give every other ratio, including zero numerators. -/
theorem native_disc_graph_cocycle (M : Scheme) [IsIntegral M] :
    nativeDiscGraphCocycleContract M := by
  intro ι V z hc
  obtain ⟨cover, h1, ho, he⟩ := hc
  obtain ⟨i, hi⟩ := cover (genericPoint M)
  have : Nonempty (V i) := ⟨⟨_, hi⟩⟩
  let x : ι → M.functionField := fun j => M.germToFunctionField (V i) (z i j)
  have hn (j : ι) : x j ≠ 0 ↔ Nonempty (V j) := by
    rw [← isUnit_iff_ne_zero]
    change IsUnit (M.presheaf.germ (V i) (genericPoint M) hi (z i j)) ↔ _
    rw [← M.mem_basicOpen, ho]
    exact ⟨fun h => ⟨⟨_, h.2⟩⟩, fun h => ⟨hi, generic_mem_chart _ h⟩⟩
  refine ⟨x, ⟨i, ?_⟩, hn, ?_⟩
  · unfold x
    rw [h1, map_one]
  intro k hk j
  have hy : genericPoint M ∈ V i ⊓ V k := ⟨hi, generic_mem_chart _ hk⟩
  have h := congrArg (M.presheaf.germ (V i ⊓ V k) (genericPoint M) hy) (he i k j)
  simp only [map_mul, M.presheaf.germ_res_apply] at h
  rw [eq_div_iff ((hn k).mpr hk), mul_comm]
  exact h.symm

end DifferentialGeometry.PDE.RicciFlow
end
