import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The Gram density converts a basis-normalized Haar measure into metric volume. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace Module.Basis

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The square root of the Gram determinant is the volume of the basis parallelepiped. -/
theorem volume_parallelepiped_eq_sqrt_det_gram (b : Basis ι ℝ E) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    volume (_root_.parallelepiped b) = ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ b).det) := by
  let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  dsimp only
  let e : ι ≃ Fin (finrank ℝ E) :=
    Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  let o := (stdOrthonormalBasis ℝ E).reindex e.symm
  have hGram : (Matrix.gram ℝ b).det = (o.toBasis.det b) ^ 2 := by
    rw [Matrix.gram_eq_conjTranspose_mul o, Matrix.det_mul, Matrix.det_conjTranspose]
    simp only [star_trivial, Basis.det_apply, pow_two]
    rfl
  rw [← o.addHaar_eq_volume, addHaar_parallelepiped, hGram, Real.sqrt_sq_eq_abs]

/-- No orthonormality assumption on the supplied basis is needed for volume calibration. -/
theorem sqrt_det_gram_smul_addHaar (b : Basis ι ℝ E) :
    let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
    ENNReal.ofReal (Real.sqrt (Matrix.gram ℝ b).det) • b.addHaar = volume := by
  let _ : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  dsimp only
  conv_rhs => rw [addHaarMeasure_unique volume b.parallelepiped]
  rw [Basis.coe_parallelepiped, b.volume_parallelepiped_eq_sqrt_det_gram, Basis.addHaar_def]

end Module.Basis
