/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Almost-everywhere transfer and integration on Euclidean rectangles

Coordinate volume is transported to product Lebesgue measure. General integrable
time weights retain their exact moments. The affine weighted estimate is a thin
specialization, so there is one product-integration proof.
-/

section
noncomputable section
open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace MeasureTheory

/-- A genuine interval a.e. property of the second coordinate holds a.e. on
any literal finite Euclidean rectangle. No measurability hypothesis on the
predicate or positivity hypothesis on the interval lengths is needed. -/
theorem ae_rectangle_of_ae_interval {P : ℝ → Prop} {a b : ℝ}
    (hP : ∀ᵐ s ∂volume.restrict (Ioo a b), P s) (c d : ℝ) :
    ∀ᵐ x ∂volume.restrict
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo c d ∧ x 1 ∈ Ioo a b}, P (x 1) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have he : MeasurePreserving e := by
    convert (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
      using 1
    rfl
  let ν := (volume.restrict (Ioo c d)).prod (volume.restrict (Ioo a b))
  have hν : (volume : Measure (ℝ × ℝ)).restrict (Ioo c d ×ˢ Ioo a b) = ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have heR : MeasurePreserving e
      (volume.restrict (e ⁻¹' (Ioo c d ×ˢ Ioo a b))) ν := by
    have h := he.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
      (Ioo c d ×ˢ Ioo a b)
    simpa only [hν] using h
  have hp : ∀ᵐ z ∂ν, P z.2 := Measure.quasiMeasurePreserving_snd.ae hP
  have h := heR.quasiMeasurePreserving.ae hp
  change ∀ᵐ x ∂volume.restrict
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo c d ∧ x 1 ∈ Ioo a b}, P (x 1) at h
  exact h

end MeasureTheory

end
end
section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

/-- Product integration with arbitrary actual time weights and exact moments.
The functions are integrable inputs, with no sign or geometric assumption. -/
theorem integrable_integral_rectangle_profile_energy
    {a b h : ℝ} (hh : 0 < h) {β γ U V D : ℝ → ℝ}
    (hβ : IntegrableOn β (Icc 0 h)) (hγ : IntegrableOn γ (Icc 0 h))
    (hU : IntegrableOn U (Icc a b)) (hV : IntegrableOn V (Icc a b))
    (hD : IntegrableOn D (Icc a b)) :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b}
    let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
      4 * ((1 - β (x 0)) * U (x 1) + β (x 0) * V (x 1)) + γ (x 0) * D (x 1)
    IntegrableOn B Q ∧
      (∫ x in Q, B x) =
        4 * ((h - ∫ t in Icc 0 h, β t) * (∫ s in Icc a b, U s) +
          (∫ t in Icc 0 h, β t) * (∫ s in Icc a b, V s)) +
          (∫ t in Icc 0 h, γ t) * (∫ s in Icc a b, D s) := by
  dsimp only
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  have he : MeasurePreserving e := by
    convert (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
      using 1
    rfl
  let ν := (volume.restrict (Ioo 0 h)).prod (volume.restrict (Ioo a b))
  have hν : (volume : Measure (ℝ × ℝ)).restrict (Ioo 0 h ×ˢ Ioo a b) = ν := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have heR : MeasurePreserving e
      (volume.restrict (e ⁻¹' (Ioo 0 h ×ˢ Ioo a b))) ν := by
    have hi := he.restrict_preimage_emb e.toHomeomorph.measurableEmbedding
      (Ioo 0 h ×ˢ Ioo a b)
    simpa only [hν] using hi
  have hβo := hβ.mono_set Ioo_subset_Icc_self
  have hγo := hγ.mono_set Ioo_subset_Icc_self
  have hl : IntegrableOn (fun t => 1 - β t) (Ioo 0 h) :=
    (integrable_const (1 : ℝ)).sub hβo
  have hUo := hU.mono_set Ioo_subset_Icc_self
  have hVo := hV.mono_set Ioo_subset_Icc_self
  have hDo := hD.mono_set Ioo_subset_Icc_self
  have hfirst : Integrable (fun z : ℝ × ℝ => (1 - β z.1) * U z.2) ν := hl.mul_prod hUo
  have hsecond : Integrable (fun z : ℝ × ℝ => β z.1 * V z.2) ν := hβo.mul_prod hVo
  have hthird : Integrable (fun z : ℝ × ℝ => γ z.1 * D z.2) ν := hγo.mul_prod hDo
  have h12 : Integrable (fun z : ℝ × ℝ =>
      (1 - β z.1) * U z.2 + β z.1 * V z.2) ν := hfirst.add hsecond
  have h4 : Integrable (fun z : ℝ × ℝ =>
      4 * ((1 - β z.1) * U z.2 + β z.1 * V z.2)) ν := h12.const_mul 4
  let B : ℝ × ℝ → ℝ := fun z =>
    4 * ((1 - β z.1) * U z.2 + β z.1 * V z.2) + γ z.1 * D z.2
  have hB : Integrable B ν := ((hfirst.add hsecond).const_mul 4).add hthird
  have hmeasure : (volume.restrict (Ioo 0 h)).real univ = h := by
    rw [measureReal_restrict_apply_univ, Measure.real, Real.volume_Ioo,
      sub_zero, ENNReal.toReal_ofReal hh.le]
  have hil : (∫ t in Ioo 0 h, 1 - β t) = h - ∫ t in Icc 0 h, β t := by
    rw [integral_sub (integrable_const (1 : ℝ)) hβo, integral_const, hmeasure,
      smul_eq_mul, mul_one, ← integral_Icc_eq_integral_Ioo]
  have hiB : (∫ z, B z ∂ν) =
      4 * ((h - ∫ t in Icc 0 h, β t) * (∫ s in Icc a b, U s) +
        (∫ t in Icc 0 h, β t) * (∫ s in Icc a b, V s)) +
        (∫ t in Icc 0 h, γ t) * (∫ s in Icc a b, D s) := by
    dsimp only [B]
    rw [integral_add h4 hthird,
      integral_const_mul, integral_add hfirst hsecond,
      integral_prod_mul (fun t => 1 - β t) U
        (μ := volume.restrict (Ioo 0 h)) (ν := volume.restrict (Ioo a b)),
      integral_prod_mul β V
        (μ := volume.restrict (Ioo 0 h)) (ν := volume.restrict (Ioo a b)),
      integral_prod_mul γ D
        (μ := volume.restrict (Ioo 0 h)) (ν := volume.restrict (Ioo a b)), hil]
    simp only [← integral_Icc_eq_integral_Ioo]
  have hcomp := heR.integrable_comp_of_integrable hB
  have hie := heR.integral_comp e.toHomeomorph.measurableEmbedding B
  change IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) => B (e x))
    (e ⁻¹' (Ioo 0 h ×ˢ Ioo a b)) ∧ _
  exact ⟨hcomp, hie.trans hiB⟩


/-- Exact integration of the weighted majorant supplied by the actual
short-geodesic endpoint estimate. The three endpoint functions are arbitrary
integrable real functions; no sign or desired energy-bound premise is used. -/
theorem integrable_integral_rectangle_weighted_endpoint_energy
    {a b h : ℝ} (hh : 0 < h) {U V D : ℝ → ℝ}
    (hU : IntegrableOn U (Icc a b)) (hV : IntegrableOn V (Icc a b))
    (hD : IntegrableOn D (Icc a b)) :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | x 0 ∈ Ioo 0 h ∧ x 1 ∈ Ioo a b}
    let B : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
      4 * ((1 - x 0 / h) * U (x 1) + (x 0 / h) * V (x 1)) + h⁻¹ ^ 2 * D (x 1)
    IntegrableOn B Q ∧
      (∫ x in Q, B x) =
        2 * h * ((∫ s in Icc a b, U s) + ∫ s in Icc a b, V s) +
          h⁻¹ * ∫ s in Icc a b, D s := by
  have hβ : IntegrableOn (fun t : ℝ => t / h) (Icc 0 h) :=
    (show Continuous (fun t : ℝ => t / h) by fun_prop).continuousOn.integrableOn_Icc
  have hmoment : (∫ t in Icc 0 h, t / h) = h / 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hh.le,
      intervalIntegral.integral_div, integral_id]
    simp only [zero_pow two_ne_zero, sub_zero]
    field_simp [hh.ne']
  have hspeed : (∫ _ in Icc (0 : ℝ) h, h⁻¹ ^ 2) = h⁻¹ := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal hh.le, smul_eq_mul]
    field_simp [hh.ne']
  obtain ⟨hi, heq⟩ := integrable_integral_rectangle_profile_energy
    (β := fun t => t / h) (γ := fun _ => h⁻¹ ^ 2)
    hh hβ (integrable_const _) hU hV hD
  refine ⟨hi, ?_⟩
  rw [hmoment, hspeed] at heq
  convert heq using 1
  ring

end MeasureTheory

end
end
