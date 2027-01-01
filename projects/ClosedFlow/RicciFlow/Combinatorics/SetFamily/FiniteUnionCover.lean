/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Combinatorics.SetFamily.IteratedCover

/-! # Combining finite covers without changing their center sets -/

set_option autoImplicit false
open scoped BigOperators

namespace Set

/-- A finite family of sets with a common real covering bound has a
cover bounded by the family cardinality times that bound. Centers stay
in the union; the sets may overlap, be infinite, or be empty. -/
theorem exists_finset_cover_finite_union
    {ι α : Type*} (F : Finset ι) (Q : ι → Set α) (U : α → Set α) (B : ℝ)
    (hcover : ∀ i ∈ F, ∃ v : Finset α, (v : Set α) ⊆ Q i ∧
      (v.card : ℝ) ≤ B ∧ Q i ⊆ ⋃ x ∈ v, U x) :
    ∃ v : Finset α, (v : Set α) ⊆ ⋃ i ∈ F, Q i ∧
      (v.card : ℝ) ≤ (F.card : ℝ) * B ∧ (⋃ i ∈ F, Q i) ⊆ ⋃ x ∈ v, U x := by
  classical
  choose v hvQ hvB hvcover using (fun i : {i // i ∈ F} => hcover i.1 i.2)
  refine ⟨F.attach.biUnion v, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact mem_iUnion₂.mpr ⟨i.1, i.2, hvQ i hi⟩
  · calc
      ((F.attach.biUnion v).card : ℝ) ≤ ∑ i ∈ F.attach, ((v i).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le (s := F.attach) (t := v))
      _ ≤ ∑ _i ∈ F.attach, B := Finset.sum_le_sum (fun i _ => hvB i)
      _ = (F.card : ℝ) * B := by simp
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hvcover ⟨i, hi⟩ hxi)
    exact mem_iUnion₂.mpr ⟨y,
      Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, hy⟩, hxy⟩

end Set
