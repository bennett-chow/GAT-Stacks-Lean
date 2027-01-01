import Mathlib.Analysis.InnerProductSpace.Orientation

/-! A top-degree alternating form is its oriented orthonormal coefficient times volume. -/
noncomputable section

namespace AlternatingMap

/-- Evaluation on an oriented orthonormal basis is the scalar coefficient of a top form
relative to the established metric volume form. This includes degree zero. -/
theorem eq_smul_volumeForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (Module.finrank ℝ E = n)]
    (f : E [⋀^Fin n]→ₗ[ℝ] ℝ) (o : Orientation ℝ E (Fin n))
    (b : OrthonormalBasis (Fin n) ℝ E) (hb : b.toBasis.orientation = o) :
    f = f b • o.volumeForm := by
  rw [o.volumeForm_robust b hb]
  exact f.eq_smul_basis_det b.toBasis

end AlternatingMap
