import Continuation.SpinCCompatibility.WeightedHaarCompatibility
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The exact Haar normalization of the donor's fixed Euclidean identification -/

noncomputable section
open MeasureTheory Module
namespace Smoothability.SpinSpinCCompatibility

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The donor's arbitrary continuous linear identification carries a positive Haar scale.
No isometry property of `toEuclidean` is asserted or needed. -/
theorem exists_volume_eq_smul_toEuclidean_haar :
    ∃ c : ℝ, 0 < c ∧
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =
        ENNReal.ofReal c • Measure.map (toEuclidean (E := E)) (Module.finBasis ℝ E).addHaar := by
  let b := (Module.finBasis ℝ E).map (toEuclidean (E := E)).toLinearEquiv
  let c := (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
  refine ⟨|(b.det c)⁻¹|, abs_pos.mpr (inv_ne_zero (b.isUnit_det c).ne_zero), ?_⟩
  rw [(Module.finBasis ℝ E).map_addHaar (toEuclidean (E := E))]
  exact (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).addHaar_eq_volume.symm.trans
    (basis_addHaar_change b c)

/-- Exact scalar normalization also applies to arbitrary restricted chart integrals. -/
theorem integral_volume_eq_smul_toEuclidean_haar
    {c : ℝ} (hc : 0 < c)
    (hμ : (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) =
      ENNReal.ofReal c • Measure.map (toEuclidean (E := E)) (Module.finBasis ℝ E).addHaar)
    (K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :
    ∫ y in K, f y = c *
      ∫ y in K, f y ∂Measure.map (toEuclidean (E := E)) (Module.finBasis ℝ E).addHaar := by
  rw [hμ, Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hc.le]
  rfl

end Smoothability.SpinSpinCCompatibility
