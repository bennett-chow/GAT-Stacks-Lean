/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.LipschitzChangeOfVariables
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Reciprocal triangular coordinates and actual slice measurability

The reciprocal map is nonsingular for nonzero normal and transverse scales.
Its actual quasi-measure-preserving property transports almost-everywhere
measurability. No collapsed zero-depth substitution is used.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A reciprocal first coordinate and the corresponding transverse dilation.
For the actual seam use A=2hq, B=sqrt(2)h, and shift q. -/
def seamReciprocalMap (A B q : ℝ) (x : ℝ × E) : ℝ × E :=
  (A / (x.1 + q), (B / (x.1 + q)) • x.2)

private def seamReciprocalInv (A B q : ℝ) (x : ℝ × E) : ℝ × E :=
  (A / x.1 - q, (A / (B * x.1)) • x.2)

private theorem seamReciprocalInv_map {A B q : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (x : ℝ × E) (hx : x.1 + q ≠ 0) :
    seamReciprocalInv A B q (seamReciprocalMap A B q x) = x := by
  apply Prod.ext
  · change A / (A / (x.1 + q)) - q = x.1
    field_simp [hx, hA]
    ring
  · change (A / (B * (A / (x.1 + q)))) • ((B / (x.1 + q)) • x.2) = x.2
    rw [smul_smul]
    have hc : A / (B * (A / (x.1 + q))) * (B / (x.1 + q)) = 1 := by
      field_simp [hx, hA, hB]
    rw [hc, one_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- At every genuine positive numerator, the reciprocal slice map preserves
null sets from its positive-denominator domain. This derives the actual
measurability needed for rough face data, without a smooth-data premise. -/
theorem quasiMeasurePreserving_seamReciprocalMap
    (μ : Measure (ℝ × E)) [Measure.IsAddHaarMeasure μ]
    {A B q : ℝ} (hA : 0 < A) (hB : B ≠ 0) :
    Measure.QuasiMeasurePreserving (seamReciprocalMap (E := E) A B q)
      (μ.restrict {x : ℝ × E | 0 < x.1 + q}) μ := by
  let T : Set (ℝ × E) := Ioi (0 : ℝ) ×ˢ (univ : Set E)
  have hcont : ContDiffOn ℝ 1 (seamReciprocalInv (E := E) A B q) T := by
    apply ContDiffOn.prodMk
    · exact (contDiffOn_const.div contDiff_fst.contDiffOn
        (fun x hx => hx.1.ne')).sub contDiffOn_const
    · exact (contDiffOn_const.div
        (contDiffOn_const.mul contDiff_fst.contDiffOn)
        (fun x hx => mul_ne_zero hB hx.1.ne')).smul contDiff_snd.contDiffOn
  have hlocal : LocallyLipschitzOn T (seamReciprocalInv (E := E) A B q) :=
    hcont.locallyLipschitzOn (convex_Ioi (0 : ℝ) |>.prod convex_univ)
  have hm : Measurable (seamReciprocalMap (E := E) A B q) := by
    exact (measurable_const.div (measurable_fst.add measurable_const)).prodMk
      ((measurable_const.div (measurable_fst.add measurable_const)).smul measurable_snd)
  refine ⟨hm, Measure.AbsolutelyContinuous.mk ?_⟩
  intro S hS hnull
  rw [Measure.map_apply hm hS, Measure.restrict_apply (hm hS)]
  have hnull' : μ (S ∩ T) = 0 := measure_mono_null inter_subset_left hnull
  have himage : μ (seamReciprocalInv A B q '' (S ∩ T)) = 0 :=
    (hlocal.mono inter_subset_right).addHaar_image_eq_zero rfl hnull'
  apply measure_mono_null _ himage
  intro x hx
  have hx0 : 0 < x.1 + q := hx.2
  refine ⟨seamReciprocalMap A B q x, ⟨hx.1, ?_⟩,
    seamReciprocalInv_map hA.ne' hB x hx0.ne'⟩
  exact ⟨div_pos hA hx0, mem_univ _⟩

/-- A genuinely a.e. strongly measurable rough face function remains so on
an actual noncollapsed seam slice. -/
theorem AEStronglyMeasurable.comp_seamReciprocalMap
    {F : Type*} [TopologicalSpace F]
    (μ : Measure (ℝ × E)) [Measure.IsAddHaarMeasure μ]
    {A B q : ℝ} (hA : 0 < A) (hB : B ≠ 0)
    {f : ℝ × E → F} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun x => f (seamReciprocalMap A B q x))
      (μ.restrict {x : ℝ × E | 0 < x.1 + q}) :=
  hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_seamReciprocalMap μ hA hB)

end MeasureTheory
end
