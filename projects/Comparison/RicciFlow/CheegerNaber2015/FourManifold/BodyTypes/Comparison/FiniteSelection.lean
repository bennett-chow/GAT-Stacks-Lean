import Mathlib.Data.Finset.Image
import Mathlib.Order.Monotone.Basic

/-! Finite selection of actual reference objects from sequential comparison. -/
namespace DifferentialGeometry.FourManifold

/-- If every sequence contains an earlier object that represents a later one, finitely many
original objects represent the entire family. The comparison need not be an equivalence relation. -/
theorem exists_finite_representatives_of_sequence {A : Type*} (R : A → A → Prop)
    (h : ∀ f : ℕ → A, ∃ i j, i < j ∧ R (f i) (f j)) :
    ∃ T : Finset A, ∀ a, ∃ b ∈ T, R b a := by
  classical
  by_contra! hbad
  choose p hp using hbad
  let S : ℕ → Finset A := Nat.rec ∅ (fun _ t => insert (p t) t)
  have hmono : Monotone S := monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
  obtain ⟨i,j,hij,hR⟩ := h (fun n => p (S n))
  have hmem : p (S i) ∈ S (i+1) := Finset.mem_insert_self .. 
  exact hp (S j) _ (hmono hij hmem) hR

end DifferentialGeometry.FourManifold
