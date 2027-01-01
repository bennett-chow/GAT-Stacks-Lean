/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.FacePyramid
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Transverse seam coordinates and their differential

The actual triangular chart has the derived signed determinant. Its
public differentiability lemma shares the private differential calculation
with change of variables without exposing private factorization data.
-/

noncomputable section

open Set Module MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The exact transverse change of variables on a normal seam slice. -/
def seamTransverseMap (c q : ℝ) (p : ℝ × E) : ℝ × E :=
  (p.1, ((p.1 + q) / c) • p.2)

private def seamTransverseLinear (c : ℝ) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  ContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℝ)
    (c⁻¹ • ContinuousLinearMap.id ℝ E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_seamTransverseMap (c q : ℝ) (p : ℝ × E) :
    HasFDerivAt (seamTransverseMap (E := E) c q)
      ((seamTransverseLinear c).comp
        (fderiv ℝ (facePyramidMap (E := E) 1) (p + (q, 0)))) p := by
  have hin := (hasFDerivAt_id (𝕜 := ℝ) p).add_const (q, (0 : E))
  have hmid := (differentiable_facePyramidMap (E := E) 1 (p + (q, 0))).hasFDerivAt
  have hout := ((seamTransverseLinear (E := E) c).hasFDerivAt
    (x := facePyramidMap 1 (p + (q, 0)))).sub_const (q, (0 : E))
  have hc := hout.comp p (hmid.comp p hin)
  have heq : (fun x : ℝ × E =>
      seamTransverseLinear c (facePyramidMap 1 (x + (q, 0))) - (q, 0)) =
      seamTransverseMap c q := by
    funext x
    apply Prod.ext
    · simp [seamTransverseLinear, facePyramidMap, seamTransverseMap]
    · simp [seamTransverseLinear, facePyramidMap, seamTransverseMap,
        smul_smul, div_eq_mul_inv, mul_comm]
  simp only [Function.comp_def, id_eq] at hc
  simpa only [ContinuousLinearMap.comp_id, heq] using hc

omit [MeasurableSpace E] [BorelSpace E] in
/-- The genuine signed determinant on each seam fiber. -/
theorem det_fderiv_seamTransverseMap (c q : ℝ) (p : ℝ × E) :
    (fderiv ℝ (seamTransverseMap (E := E) c q) p).det =
      ((p.1 + q) / c) ^ finrank ℝ E := by
  rw [(hasFDerivAt_seamTransverseMap c q p).fderiv]
  change LinearMap.det ((seamTransverseLinear c).toLinearMap.comp
    (fderiv ℝ (facePyramidMap (E := E) 1) (p + (q, 0))).toLinearMap) = _
  rw [LinearMap.det_comp]
  have hL : (seamTransverseLinear (E := E) c).det = (c⁻¹) ^ finrank ℝ E := by
    change (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (c⁻¹ • (LinearMap.id : E →ₗ[ℝ] E))).det = _
    rw [LinearMap.det_prodMap]
    simp
  change (seamTransverseLinear (E := E) c).det *
    (fderiv ℝ (facePyramidMap (E := E) 1) (p + (q, 0))).det = _
  rw [hL, det_fderiv_facePyramidMap]
  simp only [Prod.fst_add, one_mul]
  rw [div_pow, div_eq_mul_inv, inv_pow]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The actual transverse seam chart is differentiable everywhere. -/
theorem differentiable_seamTransverseMap (c q : ℝ) :
    Differentiable ℝ (seamTransverseMap (E := E) c q) :=
  fun p => (hasFDerivAt_seamTransverseMap c q p).differentiableAt

end MeasureTheory
end
