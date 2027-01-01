import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Support

/-! Difference support for genuine sections with their original fiber norms. -/
namespace Smoothability.DiracSupportedGraph
open Set Function
variable {M : Type*} [TopologicalSpace M] {V : M → Type*}
  [∀ x, NormedAddCommGroup (V x)]

/-- Subtraction does not introduce support outside the two original section supports. -/
theorem tsupport_norm_sub_subset (s t : ∀ x, V x) :
    tsupport (fun x => ‖s x - t x‖) ⊆
      tsupport (fun x => ‖s x‖) ∪ tsupport (fun x => ‖t x‖) := by
  apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
  intro x hx
  by_contra hn
  have hs : s x = 0 := norm_eq_zero.mp
    (image_eq_zero_of_notMem_tsupport (f := fun y => ‖s y‖) (fun h => hn (Or.inl h)))
  have ht : t x = 0 := norm_eq_zero.mp
    (image_eq_zero_of_notMem_tsupport (f := fun y => ‖t y‖) (fun h => hn (Or.inr h)))
  exact hx (by dsimp only; rw [hs, ht, sub_self, norm_zero])

/-- A fixed outer cutoff remains one on the support of every supported difference. -/
theorem one_on_tsupport_norm_sub (η : M → ℝ) (s t : ∀ x, V x)
    (hs : ∀ x ∈ tsupport (fun x => ‖s x‖), η x = 1)
    (ht : ∀ x ∈ tsupport (fun x => ‖t x‖), η x = 1) :
    ∀ x ∈ tsupport (fun x => ‖s x - t x‖), η x = 1 := by
  intro x hx
  rcases tsupport_norm_sub_subset s t hx with hx | hx
  · exact hs x hx
  · exact ht x hx
end Smoothability.DiracSupportedGraph
