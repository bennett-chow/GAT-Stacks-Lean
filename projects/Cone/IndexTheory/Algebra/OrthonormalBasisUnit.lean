import Mathlib.Analysis.InnerProductSpace.Orientation

/-! # Positive orthonormal frames with a prescribed first unit vector -/
noncomputable section
open Module Set
namespace Orientation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- In dimension at least two, a unit vector is the first vector of a positive
orthonormal basis for any specified orientation. -/
theorem exists_orthonormalBasis_first_eq
    (o : Orientation ℝ E (Fin (n+2))) (hdim : finrank ℝ E = n+2)
    (u : E) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (n+2)) ℝ E,
      b.toBasis.orientation = o ∧ b 0 = u := by
  classical
  let v : Fin (n+2) → E := fun _ => u
  have hv : Orthonormal ℝ (({0} : Set (Fin (n+2))).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simp only [domRestrict_apply,v,real_inner_self_eq_norm_sq,hu,one_pow,ite_true]
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simpa only [Fintype.card_fin] using hdim)
  have hb0 : b 0 = u := hb 0 (mem_singleton 0)
  by_cases hp : b.toBasis.orientation = o
  · exact ⟨b,hp,hb0⟩
  let e := b.toBasis.unitsSMul (Function.update 1 (1 : Fin (n+2)) (-1))
  have he (i : Fin (n+2)) : e i = b i ∨ e i = -b i := by
    by_cases hi : i = 1
    · subst i
      right
      simp [e,Basis.unitsSMul_apply]
    · left
      simp [e,Basis.unitsSMul_apply,hi]
  have hon : Orthonormal ℝ e := b.orthonormal.orthonormal_of_forall_eq_or_eq_neg he
  refine ⟨e.toOrthonormalBasis hon,?_,?_⟩
  · rw [Basis.toBasis_toOrthonormalBasis,Basis.orientation_neg_single]
    exact ((b.toBasis.orientation_eq_or_eq_neg o).resolve_left (fun h => hp h.symm)).symm
  · rw [Basis.coe_toOrthonormalBasis]
    simpa [e,Basis.unitsSMul_apply] using hb0

end Orientation
