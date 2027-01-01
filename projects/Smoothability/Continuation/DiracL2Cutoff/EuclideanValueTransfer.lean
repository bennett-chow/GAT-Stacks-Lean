import Continuation.SpinCCompatibility.EuclideanHaarCompatibility
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Exact value transport under the literal `toEuclidean` map. Its Haar scale
is retained, and no isometry or measure-preserving property is assumed. -/
noncomputable section
open MeasureTheory Module
namespace Smoothability.SpinSpinCCompatibility

section ChangeCoordinates
variable {E E' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [NormedAddCommGroup F]

/-- Exact inverse-coordinate change of variables for the pushed measure.
This equality itself needs no integrability hypothesis. -/
theorem integral_norm_sq_comp_symm_map (L : E ≃L[ℝ] E')
    (μ : Measure E) (f : E → F) :
    (∫ y, ‖f (L.symm y)‖ ^ 2 ∂Measure.map L μ) = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  let e : E ≃ᵐ E' := L.toHomeomorph.toMeasurableEquiv
  calc
    (∫ y, ‖f (L.symm y)‖ ^ 2 ∂Measure.map L μ) =
        ∫ x, ‖f (L.symm (L x))‖ ^ 2 ∂μ := by
      change (∫ y, ‖f (L.symm y)‖ ^ 2 ∂Measure.map e μ) =
        ∫ x, ‖f (L.symm (e x))‖ ^ 2 ∂μ
      exact integral_map_equiv e _
    _ = _ := by simp only [L.symm_apply_apply]

/-- L2 membership is transported through the same measurable equivalence. -/
theorem memLp_comp_symm_map_iff (L : E ≃L[ℝ] E')
    (μ : Measure E) (f : E → F) :
    MemLp (fun y => f (L.symm y)) 2 (Measure.map L μ) ↔ MemLp f 2 μ := by
  let e : E ≃ᵐ E' := L.toHomeomorph.toMeasurableEquiv
  change MemLp (fun y => f (L.symm y)) 2 (Measure.map e μ) ↔ MemLp f 2 μ
  rw [e.memLp_map_measure_iff]
  change MemLp (fun x => f (L.symm (L x))) 2 μ ↔ MemLp f 2 μ
  simp only [L.symm_apply_apply]
end ChangeCoordinates

section Euclidean
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F]
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The original positive Haar scalar multiplies the value integral exactly. -/
theorem integral_norm_sq_toEuclidean_volume
    {c : ℝ} (hc : 0 < c)
    (hvol : (volume : Measure EuStd) = ENNReal.ofReal c •
      Measure.map (toEuclidean (E := E)) (Module.finBasis ℝ E).addHaar)
    (f : E → F) :
    (∫ y, ‖f ((toEuclidean (E := E)).symm y)‖ ^ 2) =
      c * ∫ x, ‖f x‖ ^ 2 ∂(Module.finBasis ℝ E).addHaar := by
  rw [hvol, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
    integral_norm_sq_comp_symm_map, smul_eq_mul]

/-- Finite scalar rescaling preserves the transported L2 membership. -/
theorem memLp_comp_toEuclidean_symm_volume
    {c : ℝ}
    (hvol : (volume : Measure EuStd) = ENNReal.ofReal c •
      Measure.map (toEuclidean (E := E)) (Module.finBasis ℝ E).addHaar)
    {f : E → F} (hf : MemLp f 2 (Module.finBasis ℝ E).addHaar) :
    MemLp (fun y => f ((toEuclidean (E := E)).symm y)) 2 volume := by
  rw [hvol]
  exact ((memLp_comp_symm_map_iff (toEuclidean (E := E))
    (Module.finBasis ℝ E).addHaar f).mpr hf).smul_measure ENNReal.ofReal_ne_top

/-- The positive normalization is chosen before any function or section. -/
theorem exists_integral_norm_sq_toEuclidean_volume :
    ∃ c : ℝ, 0 < c ∧ ∀ f : E → F,
      (∫ y, ‖f ((toEuclidean (E := E)).symm y)‖ ^ 2) =
        c * ∫ x, ‖f x‖ ^ 2 ∂(Module.finBasis ℝ E).addHaar := by
  obtain ⟨c, hc, hvol⟩ := exists_volume_eq_smul_toEuclidean_haar (E := E)
  exact ⟨c, hc, integral_norm_sq_toEuclidean_volume hc hvol⟩
end Euclidean

end Smoothability.SpinSpinCCompatibility
