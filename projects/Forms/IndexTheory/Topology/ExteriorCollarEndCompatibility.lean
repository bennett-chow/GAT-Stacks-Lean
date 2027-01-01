import IndexTheory.Topology.ExteriorCollarRadius
import Mathlib.Topology.PartialHomeomorph.Defs

/-! # Compatibility of the closed collar with its actual open end chart -/
noncomputable section
open Set
namespace IndexTheory
variable {M L : Type*} [TopologicalSpace M] [TopologicalSpace L] {K : Set M}
  (e : (L × Ici (0 : ℝ)) ≃ₜ ↥((interior K)ᶜ))
  (hboundary : ∀ z : L, (e (z,⟨0,by simp⟩) : M) ∈ K)
  (hzero : ∀ x : ↥((interior K)ᶜ), (x : M) ∈ K → (e.symm x).2.val = 0)
  (p : OpenPartialHomeomorph (L × ℝ) M)
  (hsource : p.source = univ ×ˢ Ioi (0 : ℝ))
  (hp : ∀ (z : L) (r : ℝ) (hr : 0 < r),
    p (z,r) = (e (z,⟨r,hr.le⟩) : M))

include hboundary hzero hsource hp

/-- The actual positive-radius chart covers exactly the complement of the
same compact core, as a consequence of its compatibility with the closed collar. -/
theorem exteriorCollar_open_target_eq : p.target = Kᶜ := by
  ext x
  constructor
  · intro hx
    have hs := p.map_target hx
    rw [hsource] at hs
    have hr : 0 < (p.symm x).2 := hs.2
    have he : x = (e ((p.symm x).1,⟨(p.symm x).2,hr.le⟩) : M) :=
      (p.right_inv hx).symm.trans (hp _ _ hr)
    intro hK
    have hz := hzero (e ((p.symm x).1,⟨(p.symm x).2,hr.le⟩)) (he ▸ hK)
    simp only [e.symm_apply_apply] at hz
    exact hr.ne' hz
  · intro hx
    let y : ↥((interior K)ᶜ) := ⟨x,fun hi => hx (interior_subset hi)⟩
    have hr : 0 < (e.symm y).2.val := by
      apply lt_of_le_of_ne (e.symm y).2.property
      intro hz
      have he : e.symm y = ((e.symm y).1,⟨0,by simp⟩) := by
        apply Prod.ext
        · rfl
        · exact Subtype.ext hz.symm
      have hm := hboundary (e.symm y).1
      rw [← he,e.apply_symm_apply] at hm
      exact hx hm
    have hs : ((e.symm y).1,(e.symm y).2.val) ∈ p.source := by
      rw [hsource]
      exact ⟨mem_univ _,hr⟩
    have he : p ((e.symm y).1,(e.symm y).2.val) = x := by
      rw [hp _ _ hr]
      exact congrArg Subtype.val (e.apply_symm_apply y)
    exact he ▸ p.map_source hs

omit hboundary in
/-- On the actual open chart, the extended collar radius is its literal inverse
radial coordinate. No alternative radius function is chosen. -/
theorem exteriorCollarRadius_eq_end_coordinate {x : M} (hx : x ∈ p.target) :
    exteriorCollarRadius e x = (p.symm x).2 := by
  have hs := p.map_target hx
  rw [hsource] at hs
  have hr : 0 < (p.symm x).2 := hs.2
  have he : x = (e ((p.symm x).1,⟨(p.symm x).2,hr.le⟩) : M) :=
    (p.right_inv hx).symm.trans (hp _ _ hr)
  calc
    _ = exteriorCollarRadius e (e ((p.symm x).1,⟨(p.symm x).2,hr.le⟩)) := congrArg _ he
    _ = _ := exteriorCollarRadius_apply e hzero _

/-- A coordinate truncation's complement is exactly the corresponding tail in
the same actual open end, with the same radius. -/
theorem compl_exteriorCollarTruncation_eq_end_tail {R : ℝ} (hR : 0 ≤ R) :
    (exteriorCollarTruncation e R)ᶜ = {x | x ∈ p.target ∧ R < (p.symm x).2} := by
  rw [exteriorCollarTruncation_eq_radius_sublevel e hzero hR]
  ext x
  simp only [mem_compl_iff,mem_ofPred_eq,not_le]
  constructor
  · intro hx
    have hK : x ∉ K := by
      intro h
      rw [exteriorCollarRadius_of_mem e h] at hx
      exact (not_lt_of_ge hR) hx
    have ht : x ∈ p.target := by
      rw [exteriorCollar_open_target_eq e hboundary hzero p hsource hp]
      exact hK
    exact ⟨ht,(exteriorCollarRadius_eq_end_coordinate e hzero p hsource hp ht) ▸ hx⟩
  · rintro ⟨ht,hr⟩
    rw [exteriorCollarRadius_eq_end_coordinate e hzero p hsource hp ht]
    exact hr

end IndexTheory
