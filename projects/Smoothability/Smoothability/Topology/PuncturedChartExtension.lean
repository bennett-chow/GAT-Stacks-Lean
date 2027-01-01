/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.PuncturedChart

/-! # Extending punctured coordinate maps that are constant at large radii -/

public section
noncomputable section

open Set Topology TopologicalSpace Metric

namespace Smoothability

universe u
variable {E N Z : Type u} [NormedAddCommGroup E] [ProperSpace E]
  [TopologicalSpace N] [T2Space N] [TopologicalSpace Z]

/-- A continuous map on punctured coordinates that is constant beyond radius one
extends across the rest of the punctured manifold. -/
theorem exists_puncturedChart_extension (g : C(E, N)) (hg : IsOpenEmbedding g)
    (h : C(↥({0}ᶜ : Set E), Z)) (z₀ : Z)
    (hh : ∀ v : ↥({0}ᶜ : Set E), 1 ≤ ‖(v : E)‖ → h v = z₀) :
    ∃ G : C(↥({g 0}ᶜ : Set N), Z),
      (∀ v, G (puncturedChartMap g hg.injective v) = h v) ∧
      (∀ x : ↥({g 0}ᶜ : Set N), (x : N) ∉ g '' closedBall (0 : E) 1 → G x = z₀) := by
  classical
  let U := puncturedChartRange g hg
  let e := puncturedChartHomeomorph g hg
  let G : ↥({g 0}ᶜ : Set N) → Z := fun x => if hx : x ∈ U then h (e.symm ⟨x, hx⟩) else z₀
  have hG (v : ↥({0}ᶜ : Set E)) : G (puncturedChartMap g hg.injective v) = h v := by
    have hv : puncturedChartMap g hg.injective v ∈ U := ⟨v, rfl⟩
    simp only [G, dite_eq_left hv]
    change h (e.symm (e v)) = h v
    rw [Homeomorph.symm_apply_apply]
  let K : Set ↥({g 0}ᶜ : Set N) := Subtype.val ⁻¹' (g '' closedBall (0 : E) 1)
  have hK : IsClosed K :=
    (((isCompact_closedBall (0 : E) 1).image g.continuous).isClosed).preimage continuous_subtype_val
  have hKU : K ⊆ U := by
    rintro x ⟨v, _, hv⟩
    have hv0 : v ≠ 0 := fun he => x.property (hv.symm.trans (congrArg g he))
    exact ⟨⟨v, hv0⟩, Subtype.ext hv⟩
  have hGo (x : ↥({g 0}ᶜ : Set N)) (hx : x ∉ K) : G x = z₀ := by
    by_cases hxU : x ∈ U
    · obtain ⟨v, rfl⟩ := hxU
      rw [hG]
      apply hh
      by_contra hv
      exact hx ⟨v, mem_closedBall_zero_iff.mpr (le_of_lt (lt_of_not_ge hv)), rfl⟩
    · exact dite_eq_right hxU
  have hc : Continuous G := by
    have hcover : (U : Set ↥({g 0}ᶜ : Set N)) ∪ Kᶜ = univ := by
      apply univ_subset_iff.mp
      intro x _
      by_cases hx : x ∈ K
      · exact Or.inl (hKU hx)
      · exact Or.inr hx
    rw [← continuousOn_univ, ← hcover]
    refine ContinuousOn.union_of_isOpen ?_ ?_ U.isOpen hK.isOpen_compl
    · apply continuousOn_iff_continuous_domRestrict.mpr
      have heq : (fun x : U => G x) = fun x => h (e.symm x) := by
        funext x
        exact dite_eq_left x.property
      rw [show (U : Set ↥({g 0}ᶜ : Set N)).domRestrict G = fun x : U => G x from rfl, heq]
      exact h.continuous.comp e.symm.continuous
    · exact continuousOn_const.congr hGo
  exact ⟨⟨G, hc⟩, hG, hGo⟩

end Smoothability
