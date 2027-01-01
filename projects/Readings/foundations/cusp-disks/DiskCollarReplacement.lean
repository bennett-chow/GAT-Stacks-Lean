/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Replacing a subdisk at positive collar height

The domain of the filling and the common surface may be arbitrary topological
spaces. In the application the closed set B is a slightly enlarged innermost
disk. Its boundary lies at constant positive height in a bicollar.
-/

set_option autoImplicit false
noncomputable section
open Set Function

namespace RicciFlow.Geometrization.DiskCollarReplacement

variable {D S M : Type*} [TopologicalSpace D] [TopologicalSpace S] [TopologicalSpace M]

/-- The union of the common surface at height zero and the other cut surfaces. -/
def cuts (collar : C(S × ℝ, M)) (others : Set M) : Set M :=
  range (fun s : S => collar (s, 0)) ∪ others

/-- Given a filling of the projected outer circle in the common surface, paste
it at positive height. The original map is preserved outside the interior;
the inverse image of the cut surfaces loses exactly its portion in B. -/
theorem replace_at_positive_height (B : Set D) (closedB : IsClosed B) (old : C(D, M))
    (collar : C(S × ℝ, M)) (hinj : Injective collar) (others : Set M)
    (apart : Disjoint (range collar) others) {ε : ℝ} (positive : 0 < ε)
    (fill : C(B, S)) (match_rim : ∀ x : B, (x : D) ∉ interior B →
      collar (fill x, ε) = old x) :
    ∃ newMap : C(D, M),
      (∀ x : B, newMap x = collar (fill x, ε)) ∧
      (∀ x ∉ interior B, newMap x = old x) ∧
      (newMap ⁻¹' cuts collar others = (old ⁻¹' cuts collar others) \ B) := by
  classical
  let put (x : D) : M := if h : x ∈ B then collar (fill ⟨x, h⟩, ε) else old x
  have onB (x : B) : put x = collar (fill x, ε) := by simp [put, x.property]
  have off (x : D) (hx : x ∉ interior B) : put x = old x := by
    by_cases h : x ∈ B
    · exact (onB ⟨x, h⟩).trans (match_rim ⟨x, h⟩ hx)
    · simp [put, h]
  have inCont : ContinuousOn put B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have same : B.domRestrict put = fun x : B => collar (fill x, ε) := funext onB
    rw [same]
    exact collar.continuous.comp (fill.continuous.prodMk continuous_const)
  have outCont : ContinuousOn put (interior B)ᶜ :=
    old.continuous.continuousOn.congr (fun x hx => off x hx)
  have cv : B ∪ (interior B)ᶜ = univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      by_cases h : x ∈ interior B
      · exact Or.inl (interior_subset h)
      · exact Or.inr h
  have cont := inCont.union_of_isClosed outCont closedB isOpen_interior.isClosed_compl
  rw [cv, continuousOn_univ] at cont
  refine ⟨⟨put, cont⟩, onB, off, ?_⟩
  ext x
  change put x ∈ cuts collar others ↔ old x ∈ cuts collar others ∧ x ∉ B
  by_cases hx : x ∈ B
  · have avoids : put x ∉ cuts collar others := by
      rw [onB ⟨x, hx⟩]
      rintro (⟨u,hu⟩ | hOther)
      · have height := congrArg Prod.snd (hinj hu)
        exact positive.ne' height.symm
      · exact Set.disjoint_left.mp apart ⟨_, rfl⟩ hOther
    simp [hx, avoids]
  · have ho : x ∉ interior B := fun h => hx (interior_subset h)
    simp [hx, off x ho]

end RicciFlow.Geometrization.DiskCollarReplacement

#print axioms RicciFlow.Geometrization.DiskCollarReplacement.replace_at_positive_height
