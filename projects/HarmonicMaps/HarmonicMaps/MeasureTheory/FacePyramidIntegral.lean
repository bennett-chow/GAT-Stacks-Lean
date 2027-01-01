/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Calculus.FacePyramid
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic


/-!
# Exact integration and radial L2 values on face pyramids

The actual Jacobian gives one shared weighted radial integral. Its order-zero
and order-two cases yield the value and inverse-radial L2 identities. Measures
are genuine Haar measures; strong measurability is derived before L2 membership.
-/

noncomputable section

open Set Module
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A measurable face base has a measurable pyramid under the actual chart. -/
theorem measurableSet_facePyramid {h : ℝ} (hh : 0 < h) {s : Set E}
    (hs : MeasurableSet s) : MeasurableSet (facePyramid h s) := by
  rw [← facePyramidMap_image hh s]
  exact measurable_image_of_fderivWithin (measurableSet_Ioo.prod hs)
    (fun p _ => (differentiable_facePyramidMap h p).hasFDerivAt.hasFDerivWithinAt)
    (facePyramidMap_injOn hh.ne' s)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem facePyramid_abs_det {h : ℝ} (hh : 0 < h) {s : Set E}
    {p : ℝ × E} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ s) :
    |(fderiv ℝ (facePyramidMap h) p).det| = h * p.1 ^ finrank ℝ E := by
  rw [det_fderiv_facePyramidMap, abs_of_pos (mul_pos hh (pow_pos hp.1.1 _))]

/-- Exact nonnegative change of variables, without an integrand measurability premise. -/
theorem lintegral_facePyramid_eq (μ : Measure (ℝ × E)) [Measure.IsAddHaarMeasure μ]
    {h : ℝ} (hh : 0 < h) {s : Set E} (hs : MeasurableSet s) (F : ℝ × E → ℝ≥0∞) :
    (∫⁻ x in facePyramid h s, F x ∂μ) =
      ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ s,
        ENNReal.ofReal (h * p.1 ^ finrank ℝ E) * F (facePyramidMap h p) ∂μ := by
  rw [← facePyramidMap_image hh s]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ
    (measurableSet_Ioo.prod hs)
    (fun p _ => (differentiable_facePyramidMap h p).hasFDerivAt.hasFDerivWithinAt)
    (facePyramidMap_injOn hh.ne' s)]
  exact setLIntegral_congr_fun (measurableSet_Ioo.prod hs)
    (fun p hp => by rw [facePyramid_abs_det hh hp])

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integrability on the actual pyramid is exactly weighted integrability in face coordinates. -/
theorem integrableOn_facePyramid_iff (μ : Measure (ℝ × E)) [Measure.IsAddHaarMeasure μ]
    {h : ℝ} (hh : 0 < h) {s : Set E} (hs : MeasurableSet s) (f : ℝ × E → F) :
    IntegrableOn f (facePyramid h s) μ ↔
      IntegrableOn (fun p => (h * p.1 ^ finrank ℝ E) • f (facePyramidMap h p))
        (Ioo (0 : ℝ) 1 ×ˢ s) μ := by
  have hchange := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul μ
    (measurableSet_Ioo.prod hs)
    (fun p _ => (differentiable_facePyramidMap h p).hasFDerivAt.hasFDerivWithinAt)
    (facePyramidMap_injOn hh.ne' s) f
  rw [facePyramidMap_image hh s] at hchange
  refine hchange.trans (integrable_congr ?_)
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hs)] with p hp
  rw [facePyramid_abs_det hh hp]

/-- Exact Bochner change of variables under the same polynomial chart. -/
theorem integral_facePyramid_eq (μ : Measure (ℝ × E)) [Measure.IsAddHaarMeasure μ]
    {h : ℝ} (hh : 0 < h) {s : Set E} (hs : MeasurableSet s) (f : ℝ × E → F) :
    (∫ x in facePyramid h s, f x ∂μ) =
      ∫ p in Ioo (0 : ℝ) 1 ×ˢ s,
        (h * p.1 ^ finrank ℝ E) • f (facePyramidMap h p) ∂μ := by
  rw [← facePyramidMap_image hh s]
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ
    (measurableSet_Ioo.prod hs)
    (fun p _ => (differentiable_facePyramidMap h p).hasFDerivAt.hasFDerivWithinAt)
    (facePyramidMap_injOn hh.ne' s)]
  exact setIntegral_congr_fun (measurableSet_Ioo.prod hs)
    (fun p hp => by rw [facePyramid_abs_det hh hp])

/-- Tonelli's formula retains the actual face measure and the exact radial power. -/
theorem lintegral_facePyramid_eq_lintegral_lintegral
    (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    {h : ℝ} (hh : 0 < h) {s : Set E} (hs : MeasurableSet s)
    {f : ℝ × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in facePyramid h s, f x ∂(volume.prod ν)) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ y in s,
        ENNReal.ofReal (h * t ^ finrank ℝ E) * f (h * t, t • y) ∂ν := by
  rw [lintegral_facePyramid_eq (volume.prod ν) hh hs]
  have hm : Measurable (fun p : ℝ × E =>
      ENNReal.ofReal (h * p.1 ^ finrank ℝ E) * f (facePyramidMap h p)) := by
    have hP : Continuous (facePyramidMap (E := E) h) :=
      (differentiable_facePyramidMap h).continuous
    exact (measurable_const.mul (measurable_fst.pow_const _)).ennreal_ofReal.mul
      (hf.comp hP.measurable)
  exact setLIntegral_prod _ hm.aemeasurable

/-- Fubini on the actual pyramid; its integrability hypothesis is transferred by the exact chart. -/
theorem integral_facePyramid_eq_integral_integral
    (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    {h : ℝ} (hh : 0 < h) {s : Set E} (hs : MeasurableSet s)
    {f : ℝ × E → F} (hf : IntegrableOn f (facePyramid h s) (volume.prod ν)) :
    (∫ x in facePyramid h s, f x ∂(volume.prod ν)) =
      ∫ t in Ioo (0 : ℝ) 1, ∫ y in s,
        (h * t ^ finrank ℝ E) • f (h * t, t • y) ∂ν := by
  rw [integral_facePyramid_eq (volume.prod ν) hh hs]
  exact setIntegral_prod _ ((integrableOn_facePyramid_iff (volume.prod ν) hh hs f).mp hf)

end MeasureTheory
end

noncomputable section

open Set Module MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem integral_facePyramid_radial_moment (h : ℝ) (m : ℕ) :
    (∫ t in Ioo (0 : ℝ) 1, h * t ^ m) = h / ((m + 1 : ℕ) : ℝ) := by
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero,
    Nat.cast_add, Nat.cast_one]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem facePyramid_radial_value_weight {h : ℝ} (hh : 0 < h)
    {s : Set E} {k : ℕ} (hk : k ≤ finrank ℝ E) (f : E → F)
    {p : ℝ × E} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ s) :
    (h * p.1 ^ finrank ℝ E) •
        ((((facePyramidMap h p).1 / h) ^ k)⁻¹ •
          f ((h / (facePyramidMap h p).1) • (facePyramidMap h p).2)) =
      (h * p.1 ^ (finrank ℝ E - k)) • f p.2 := by
  have hfirst : h * p.1 / h = p.1 := by field_simp
  have hsecond : (h / (h * p.1)) • (p.1 • p.2) = p.2 := by
    exact congrArg Prod.snd (facePyramidInv_map hh.ne' p hp.1.1.ne')
  change (h * p.1 ^ finrank ℝ E) •
      (((h * p.1 / h) ^ k)⁻¹ • f ((h / (h * p.1)) • (p.1 • p.2))) = _
  rw [hfirst, hsecond, smul_smul, mul_assoc, ← pow_sub₀ p.1 hp.1.1.ne' hk]

/-- Integrability and the exact value integral of a radially weighted face
function on its genuine pyramid. The actual weight is the inverse kth power
of the radial coordinate. The range k ≤ the face dimension makes the scalar
radial weight integrable at the vertex. -/
theorem integrableOn_and_integral_facePyramid_radial_value
    (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    {h : ℝ} (hh : 0 < h) {s : Set E} (hs : MeasurableSet s)
    {k : ℕ} (hk : k ≤ finrank ℝ E) {f : E → F} (hf : IntegrableOn f s ν) :
    IntegrableOn (fun x : ℝ × E => ((x.1 / h) ^ k)⁻¹ • f ((h / x.1) • x.2))
        (facePyramid h s) (volume.prod ν) ∧
      (∫ x in facePyramid h s,
        ((x.1 / h) ^ k)⁻¹ • f ((h / x.1) • x.2) ∂(volume.prod ν)) =
        (h / ((finrank ℝ E - k + 1 : ℕ) : ℝ)) • ∫ y in s, f y ∂ν := by
  have hw : IntegrableOn (fun t : ℝ => h * t ^ (finrank ℝ E - k)) (Ioo 0 1) :=
    ((continuous_const.mul (continuous_id.pow _)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hprod : IntegrableOn
      (fun p : ℝ × E => (h * p.1 ^ (finrank ℝ E - k)) • f p.2)
      (Ioo (0 : ℝ) 1 ×ˢ s) (volume.prod ν) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hw.smul_prod hf
  have hweighted : IntegrableOn
      (fun p : ℝ × E => (h * p.1 ^ finrank ℝ E) •
        ((((facePyramidMap h p).1 / h) ^ k)⁻¹ •
          f ((h / (facePyramidMap h p).1) • (facePyramidMap h p).2)))
      (Ioo (0 : ℝ) 1 ×ˢ s) (volume.prod ν) := by
    apply hprod.congr
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hs)] with p hp
    exact (facePyramid_radial_value_weight hh hk f hp).symm
  refine ⟨(integrableOn_facePyramid_iff (volume.prod ν) hh hs _).mpr hweighted, ?_⟩
  rw [integral_facePyramid_eq (volume.prod ν) hh hs]
  calc
    _ = ∫ p in Ioo (0 : ℝ) 1 ×ˢ s,
        (h * p.1 ^ (finrank ℝ E - k)) • f p.2 ∂(volume.prod ν) :=
      setIntegral_congr_fun (measurableSet_Ioo.prod hs)
        (fun p hp => facePyramid_radial_value_weight hh hk f hp)
    _ = (∫ t in Ioo (0 : ℝ) 1, h * t ^ (finrank ℝ E - k)) •
        ∫ y in s, f y ∂ν := by
      rw [← Measure.prod_restrict]
      exact integral_prod_smul (fun t : ℝ => h * t ^ (finrank ℝ E - k)) f
    _ = _ := by rw [integral_facePyramid_radial_moment]

/-- An actual L² face function on a finite-measure base gives an L² degree-zero
value on the pyramid, with its exact squared-norm integral. The finite-base
hypothesis is explicit and is automatic for the bounded cubical faces.
No boundary trace or weak-gradient assertion is included. -/
theorem MemLp.facePyramid_value_and_integral_sq_norm
    (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    {h : ℝ} (hh : 0 < h) {s : Set E} (hs : MeasurableSet s)
    [IsFiniteMeasure (ν.restrict s)] {f : E → F} (hf : MemLp f 2 (ν.restrict s)) :
    MemLp (fun x : ℝ × E => f ((h / x.1) • x.2)) 2
        ((volume.prod ν).restrict (facePyramid h s)) ∧
      (∫ x in facePyramid h s, ‖f ((h / x.1) • x.2)‖ ^ 2 ∂(volume.prod ν)) =
        (h / ((finrank ℝ E + 1 : ℕ) : ℝ)) * ∫ y in s, ‖f y‖ ^ 2 ∂ν := by
  have hv : IntegrableOn (fun x : ℝ × E => f ((h / x.1) • x.2))
      (facePyramid h s) (volume.prod ν) := by
    have hvalue := (integrableOn_and_integral_facePyramid_radial_value ν hh hs
      (Nat.zero_le (finrank ℝ E)) (hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))).1
    simpa only [pow_zero, inv_one, one_smul] using hvalue
  have hfSq : IntegrableOn (fun y => ‖f y‖ ^ 2) s ν :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hsq := integrableOn_and_integral_facePyramid_radial_value ν hh hs
    (Nat.zero_le (finrank ℝ E)) hfSq
  simp only [pow_zero, inv_one, Nat.sub_zero, smul_eq_mul, one_mul] at hsq
  exact ⟨(memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mpr hsq.1, hsq.2⟩

end MeasureTheory
end

noncomputable section

open Set Module MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In face dimension at least two, an actual L² field on a finite-measure
face gives an L² field with inverse-radial weight on its genuine pyramid.
The squared-norm integral has the exact factor h/(n-1). This is the value
estimate needed for a separately derived degree-zero gradient formula. -/
theorem MemLp.facePyramid_inverse_radial_and_integral_sq_norm
    (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    {h : ℝ} (hh : 0 < h) {s : Set E} (hs : MeasurableSet s)
    [IsFiniteMeasure (ν.restrict s)] (hn : 2 ≤ finrank ℝ E)
    {f : E → F} (hf : MemLp f 2 (ν.restrict s)) :
    MemLp (fun x : ℝ × E => (x.1 / h)⁻¹ • f ((h / x.1) • x.2)) 2
        ((volume.prod ν).restrict (facePyramid h s)) ∧
      (∫ x in facePyramid h s,
        ‖(x.1 / h)⁻¹ • f ((h / x.1) • x.2)‖ ^ 2 ∂(volume.prod ν)) =
        (h / ((finrank ℝ E - 1 : ℕ) : ℝ)) * ∫ y in s, ‖f y‖ ^ 2 ∂ν := by
  have hvalue : IntegrableOn
      (fun x : ℝ × E => (x.1 / h)⁻¹ • f ((h / x.1) • x.2))
      (facePyramid h s) (volume.prod ν) := by
    have hi := (integrableOn_and_integral_facePyramid_radial_value ν hh hs
      (show 1 ≤ finrank ℝ E by omega)
      (hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))).1
    simpa only [pow_one] using hi
  have hfSq : IntegrableOn (fun y => ‖f y‖ ^ 2) s ν :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hsq := integrableOn_and_integral_facePyramid_radial_value ν hh hs hn hfSq
  have hfield : (fun x : ℝ × E =>
      ‖(x.1 / h)⁻¹ • f ((h / x.1) • x.2)‖ ^ 2) =
      (fun x : ℝ × E => ((x.1 / h) ^ 2)⁻¹ • ‖f ((h / x.1) • x.2)‖ ^ 2) := by
    funext x
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, smul_eq_mul]
  have hden : finrank ℝ E - 2 + 1 = finrank ℝ E - 1 := by omega
  have hfieldInt : IntegrableOn (fun x : ℝ × E =>
      ‖(x.1 / h)⁻¹ • f ((h / x.1) • x.2)‖ ^ 2)
      (facePyramid h s) (volume.prod ν) := by
    rw [hfield]
    exact hsq.1
  refine ⟨(memLp_two_iff_integrable_sq_norm hvalue.aestronglyMeasurable).mpr hfieldInt, ?_⟩
  rw [hfield, hsq.2, hden, smul_eq_mul]

end MeasureTheory
end

/-! Nonsingularity of the actual radial face projection from its Jacobian. -/

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-- The actual radial face projection is nonsingular for the restricted face
and pyramid measures. This derives null-set transport from the Jacobian formula. -/
theorem quasiMeasurePreserving_facePyramid_projection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [Measure.IsAddHaarMeasure ν]
    {h : ℝ} (hh : 0 < h) {s : Set E} (hs : MeasurableSet s) :
    Measure.QuasiMeasurePreserving (fun x : ℝ × E => (h / x.1) • x.2)
      ((volume.prod ν).restrict (facePyramid h s)) (ν.restrict s) := by
  let π : ℝ × E → E := fun x => (h / x.1) • x.2
  have hπ : Measurable π := (measurable_const.div measurable_fst).smul measurable_snd
  refine ⟨hπ, Measure.AbsolutelyContinuous.mk ?_⟩
  intro t ht ht0
  rw [Measure.map_apply hπ ht, ← lintegral_indicator_one (ht.preimage hπ),
    lintegral_facePyramid_eq (volume.prod ν) hh hs]
  have hbase : ∀ᵐ y ∂ν.restrict s, y ∉ t := measure_eq_zero_iff_ae_notMem.mp ht0
  have hp : ∀ᵐ p ∂(volume.prod ν).restrict (Ioo (0 : ℝ) 1 ×ˢ s), p.2 ∉ t := by
    rw [← Measure.prod_restrict]
    exact Measure.quasiMeasurePreserving_snd.ae hbase
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hp, ae_restrict_mem (measurableSet_Ioo.prod hs)] with p hpt hpI
  have hproj : π (facePyramidMap h p) = p.2 := by
    change (facePyramidInv h (facePyramidMap h p)).2 = p.2
    rw [facePyramidInv_map hh.ne' p hpI.1.1.ne']
  have hnot : facePyramidMap h p ∉ π ⁻¹' t := by
    change π (facePyramidMap h p) ∉ t
    rwa [hproj]
  simp only [indicator_of_notMem hnot, mul_zero, Pi.zero_apply]

end MeasureTheory
end
