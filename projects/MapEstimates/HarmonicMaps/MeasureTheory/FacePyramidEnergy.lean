/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.FacePyramidIntegral
import HarmonicMaps.Analysis.Calculus.FaceProjection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Finite energy and L2 membership of the actual pulled face gradient

The same adjoint vector field has exact energy including its normal term.
Bounded face coordinates imply finite face volume internally. Weak
differentiation of rough extensions is proved in the Sobolev layer.
-/

noncomputable section
open Set MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace EuclideanSpace

variable {n : ℕ}

private theorem norm_sq_faceGradientPullback_chart {h : ℝ} (hh : h ≠ 0)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℝ × EuclideanSpace ℝ (Fin n)) (hx : x.1 ≠ 0) :
    ‖faceGradientPullback h g ((finSuccEquivProd n).symm x)‖ ^ 2 =
      ((x.1 / h) ^ 2)⁻¹ *
        (‖g ((h / x.1) • x.2)‖ ^ 2 +
          h⁻¹ ^ 2 * ⟪g ((h / x.1) • x.2), (h / x.1) • x.2⟫ ^ 2) := by
  have hx0 : ((finSuccEquivProd n).symm x) 0 = x.1 :=
    congrArg Prod.fst ((finSuccEquivProd n).apply_symm_apply x)
  have hp : faceProjection h ((finSuccEquivProd n).symm x) = (h / x.1) • x.2 := by
    change (h / ((finSuccEquivProd n).symm x) 0) •
      (finSuccEquivProd n ((finSuccEquivProd n).symm x)).2 = _
    rw [hx0, ContinuousLinearEquiv.apply_symm_apply]
  rw [faceGradientPullback, hp, norm_sq_adjoint_fderiv_faceProjection h _
    (by rw [hx0]; exact hx), hx0, ContinuousLinearEquiv.apply_symm_apply,
    inner_smul_right]
  field_simp

private theorem face_energy_form_le {h : ℝ} (hh : 0 < h)
    (y g : EuclideanSpace ℝ (Fin n)) (hy : ∀ i, |y i| ≤ h) :
    ‖g‖ ^ 2 + h⁻¹ ^ 2 * ⟪g, y⟫ ^ 2 ≤ ((n : ℝ) + 1) * ‖g‖ ^ 2 := by
  have hb := norm_sq_adjoint_fderiv_faceProjection_pyramid_le hh one_ne_zero y g hy
  rw [norm_sq_adjoint_fderiv_faceProjection_pyramid hh.ne' one_ne_zero] at hb
  simpa only [inv_one, one_pow, one_mul, mul_one] using hb

private theorem integrable_face_energy_form {h : ℝ} (hh : 0 < h)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (hsh : ∀ y ∈ s, ∀ i, |y i| ≤ h)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : MemLp g 2 (volume.restrict s)) :
    IntegrableOn (fun y => ‖g y‖ ^ 2 + h⁻¹ ^ 2 * ⟪g y, y⟫ ^ 2) s := by
  have hmeas : AEStronglyMeasurable
      (fun y => ‖g y‖ ^ 2 + h⁻¹ ^ 2 * ⟪g y, y⟫ ^ 2) (volume.restrict s) :=
    (hg.aestronglyMeasurable.norm.pow 2).add
      (((hg.aestronglyMeasurable.inner aestronglyMeasurable_id).pow 2).const_mul (h⁻¹ ^ 2))
  apply (hg.norm.integrable_sq.const_mul ((n : ℝ) + 1)).mono' hmeas
  filter_upwards [ae_restrict_mem hs] with y hy
  rw [Real.norm_of_nonneg (by positivity)]
  exact face_energy_form_le hh y (g y) (hsh y hy)

/-- The actual pulled gradient field has finite energy in dimension at least three.
Its exact integral retains the normal correction, then yields the cubical factor.
No weak derivative of a rough extension is asserted by this integral theorem. -/
theorem integrableOn_and_integral_faceGradientPullback
    {h : ℝ} (hh : 0 < h) (hn : 2 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (hsh : ∀ y ∈ s, ∀ i, |y i| ≤ h)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : MemLp g 2 (volume.restrict s)) :
    IntegrableOn (fun x : ℝ × EuclideanSpace ℝ (Fin n) =>
      ‖faceGradientPullback h g ((finSuccEquivProd n).symm x)‖ ^ 2)
      (facePyramid h s) (volume.prod volume) ∧
    (∫ x in facePyramid h s,
      ‖faceGradientPullback h g ((finSuccEquivProd n).symm x)‖ ^ 2
        ∂(volume.prod volume)) =
      (h / ((n - 1 : ℕ) : ℝ)) * ∫ y in s, (‖g y‖ ^ 2 + h⁻¹ ^ 2 * ⟪g y, y⟫ ^ 2) ∧
    (∫ x in facePyramid h s,
      ‖faceGradientPullback h g ((finSuccEquivProd n).symm x)‖ ^ 2
        ∂(volume.prod volume)) ≤
      (((n : ℝ) + 1) * h / ((n - 1 : ℕ) : ℝ)) * ∫ y in s, ‖g y‖ ^ 2 := by
  have hqi := integrable_face_energy_form hh hs hsh hg
  have hrad := integrableOn_and_integral_facePyramid_radial_value volume hh hs
    (show 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) by simpa using hn) hqi
  have hnsub : finrank ℝ (EuclideanSpace ℝ (Fin n)) - 2 + 1 = n - 1 := by
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega
  simp only [smul_eq_mul, hnsub] at hrad
  have heq :
      (fun x : ℝ × EuclideanSpace ℝ (Fin n) =>
        ‖faceGradientPullback h g ((finSuccEquivProd n).symm x)‖ ^ 2) =ᵐ[
          (volume.prod volume).restrict (facePyramid h s)]
      (fun x => ((x.1 / h) ^ 2)⁻¹ *
        (‖g ((h / x.1) • x.2)‖ ^ 2 +
          h⁻¹ ^ 2 * ⟪g ((h / x.1) • x.2), (h / x.1) • x.2⟫ ^ 2)) := by
    filter_upwards [ae_restrict_mem (measurableSet_facePyramid hh hs)] with x hx
    exact norm_sq_faceGradientPullback_chart hh.ne' g x hx.1.ne'
  have he := (integral_congr_ae heq).trans hrad.2
  refine ⟨hrad.1.congr heq.symm, he, ?_⟩
  rw [he]
  calc
    _ ≤ (h / ((n - 1 : ℕ) : ℝ)) *
        ∫ y in s, ((n : ℝ) + 1) * ‖g y‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hh.le (Nat.cast_nonneg _))
      apply setIntegral_mono_on hqi (hg.norm.integrable_sq.const_mul _) hs
      intro y hy
      exact face_energy_form_le hh y (g y) (hsh y hy)
    _ = _ := by rw [integral_const_mul]; ring

end EuclideanSpace
end

noncomputable section
open Set MeasureTheory Module
open scoped ENNReal RealInnerProductSpace

namespace EuclideanSpace

variable {n : ℕ}

/-- The actual adjoint pullback field is L² on a bounded face pyramid in
ambient dimension at least three. Weak differentiation is proved separately. -/
theorem memLp_faceGradientPullback
    {h : ℝ} (hh : 0 < h) (hn : 2 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s)
    (hsh : ∀ y ∈ s, ∀ i, |y i| ≤ h)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : MemLp g 2 (volume.restrict s)) :
    MemLp (fun x : ℝ × EuclideanSpace ℝ (Fin n) =>
      faceGradientPullback h g ((finSuccEquivProd n).symm x)) 2
      ((volume.prod volume).restrict (facePyramid h s)) := by
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    WithLp.toLp 2 '' Metric.closedBall (0 : Fin n → ℝ) h
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).image (PiLp.continuous_toLp 2 _)
  have hsK : s ⊆ K := by
    intro y hy
    refine ⟨y.ofLp, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg hh.le).mpr (fun i => hsh y hy i)
  let : IsFiniteMeasure (volume.restrict s) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hsK).trans_lt hK.measure_lt_top).ne
  have hqi := integrable_face_energy_form hh hs hsh hg
  have hiSq : IntegrableOn (fun y => ⟪g y, y⟫ ^ 2) s := by
    apply ((hqi.sub hg.norm.integrable_sq).const_mul (h ^ 2)).congr
    filter_upwards [] with y
    change h ^ 2 * ((‖g y‖ ^ 2 + h⁻¹ ^ 2 * ⟪g y, y⟫ ^ 2) - ‖g y‖ ^ 2) =
      ⟪g y, y⟫ ^ 2
    field_simp
    ring
  have hinner : MemLp (fun y => ⟪g y, y⟫) 2 (volume.restrict s) :=
    (memLp_two_iff_integrable_sq
      (hg.aestronglyMeasurable.inner aestronglyMeasurable_id)).mpr hiSq
  have hn' : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin n)) := by simpa using hn
  have hgW := (hg.facePyramid_inverse_radial_and_integral_sq_norm volume hh hs hn').1
  have hiW := ((hinner.facePyramid_inverse_radial_and_integral_sq_norm
    volume hh hs hn').1).const_mul (-h⁻¹)
  have hx0 (x : ℝ × EuclideanSpace ℝ (Fin n)) :
      ((finSuccEquivProd n).symm x) 0 = x.1 :=
    congrArg Prod.fst ((finSuccEquivProd n).apply_symm_apply x)
  have hp (x : ℝ × EuclideanSpace ℝ (Fin n)) :
      faceProjection h ((finSuccEquivProd n).symm x) = (h / x.1) • x.2 := by
    change (h / ((finSuccEquivProd n).symm x) 0) •
      (finSuccEquivProd n ((finSuccEquivProd n).symm x)).2 = _
    rw [hx0, ContinuousLinearEquiv.apply_symm_apply]
  apply memLp_piLp_iff.mpr
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · apply MemLp.ae_eq _ hiW
    filter_upwards [ae_restrict_mem (measurableSet_facePyramid hh hs)] with x hx
    rw [faceGradientPullback_zero h g _ (by rw [hx0]; exact hx.1.ne'), hx0, hp]
    simp only [smul_eq_mul]
    field_simp
  · apply MemLp.ae_eq _ (hgW.eval_piLp i)
    filter_upwards [ae_restrict_mem (measurableSet_facePyramid hh hs)] with x hx
    rw [faceGradientPullback_succ h g _ (by rw [hx0]; exact hx.1.ne'), hx0, hp]
    change (x.1 / h)⁻¹ * g ((h / x.1) • x.2) i =
      (h / x.1) * g ((h / x.1) • x.2) i
    rw [inv_div]

end EuclideanSpace
end
