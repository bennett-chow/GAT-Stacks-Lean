/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of labelled terminal completions.
-/
import PrescribedHeat

/-! # Uniqueness of the terminal completion with prescribed distances on the labels -/

noncomputable section

namespace MMPCheck

/-- If two completions induce the same distance on the label space, the unique
isometry preserving every label sends the point labelled `y` to the point
labelled `y` in the second completion. -/
theorem label_isometry {X X' N : Type} [MetricSpace X] [MetricSpace X'] [TopologicalSpace N]
    (e : X ≃ₜ N) (e' : X' ≃ₜ N) (D : N → N → ℝ)
    (h : ∀ y z, dist (e.symm y) (e.symm z) = D y z)
    (h' : ∀ y z, dist (e'.symm y) (e'.symm z) = D y z) :
    ∃! a : X ≃ᵢ X', ∀ x, e' (a x) = e x := by
  have hi : Isometry (fun x => e'.symm (e x)) := by
    apply Isometry.of_dist_eq
    intro x z
    simpa only [Homeomorph.symm_apply_apply] using
      (h' (e x) (e z)).trans (h (e x) (e z)).symm
  let a : X ≃ᵢ X' := ⟨(e.trans e'.symm).toEquiv, hi⟩
  have ha : ∀ x, e' (a x) = e x := fun x => e'.apply_symm_apply (e x)
  refine ⟨a, ha, ?_⟩
  intro b hb
  exact IsometryEquiv.ext fun x => e'.injective ((hb x).trans (ha x).symm)

end MMPCheck
