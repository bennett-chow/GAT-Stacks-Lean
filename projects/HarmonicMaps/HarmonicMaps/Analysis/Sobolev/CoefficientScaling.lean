/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CoefficientEnergy
import HarmonicMaps.Analysis.Sobolev.StationarityScaling

import HarmonicMaps.Analysis.Sobolev.CoefficientStationarity

/-!
# Affine transport of coordinate coefficient stationarity

Use the same actual Sobolev pullback on the literal inverse-image source.
The composed coefficient A(b+r*x) gives r² energy, signed r³ stress pairing,
and the actual derivative r DA; integration uses the absolute Haar factor.
Every nonzero scalar is allowed. This composed coefficient is not asserted to
be the unnormalized pullback metric's density coefficient.

Source: Chow--Jiang--Naber, Chapter 3, rescaling discussion following
`e:stationary_integrated`, V128. Literal transport under differentiability does
not itself assert L1; the C1 compact-test theorem supplies that analytic fact.
-/

open MeasureTheory Set
open scoped ContDiff
open DifferentialGeometry.Analysis.Calculus
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Coefficient energy scales with the same chosen weak gradients and actual
inverse-image source, without a positivity or stationarity assumption. -/
theorem weakCoefficientEnergyDensity_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : E → E →L[ℝ] E) (b : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    weakCoefficientEnergyDensity (fun a => (hu a).compAddSmul b hr)
        (fun y => A (b + r • y)) x =
      r ^ 2 * weakCoefficientEnergyDensity hu A (b + r • x) := by
  simp only [weakCoefficientEnergyDensity, MemW1pWitness.compAddSmul_weakGrad,
    map_smul, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

private theorem fderiv_coefficient_comp_add_smul
    {A : E → E →L[ℝ] E} (b : E) (r : ℝ) (x : E)
    (hA : DifferentiableAt ℝ A (b + r • x)) :
    fderiv ℝ (fun y => A (b + r • y)) x = r • fderiv ℝ A (b + r • x) := by
  have hmap : HasFDerivAt (fun y : E => b + r • y)
      (r • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id x).const_smul r).const_add b
  have hh := (hA.hasFDerivAt.comp x hmap).fderiv
  change fderiv ℝ (fun y => A (b + r • y)) x = _ at hh
  rw [hh]
  apply ContinuousLinearMap.ext
  intro w
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul]

/-- The actual rescaled coefficient derivative has precisely the scalar
factor needed in the stationary stress equation. -/
theorem norm_fderiv_coefficient_compAddSmul
    {A : E → E →L[ℝ] E} (b : E) (r : ℝ) (x : E)
    (hA : DifferentiableAt ℝ A (b + r • x)) :
    ‖fderiv ℝ (fun y => A (b + r • y)) x‖ =
      |r| * ‖fderiv ℝ A (b + r • x)‖ := by
  have : NormSMulClass ℝ (E →L[ℝ] E →L[ℝ] E) :=
    @NormedSpace.toNormSMulClass ℝ (E →L[ℝ] E →L[ℝ] E) _ _ _
  rw [fderiv_coefficient_comp_add_smul b r x hA, norm_smul, Real.norm_eq_abs]

/-- Exact transport of the full coefficient pairing, including its derivative
term. The coefficient derivative is the actual derivative at the image point. -/
theorem weakCoefficientStressPairing_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {A : E → E →L[ℝ] E} (b : E) {r : ℝ} (hr : r ≠ 0)
    {X : E → E} (x : E) (hX : DifferentiableAt ℝ X x)
    (hA : DifferentiableAt ℝ A (b + r • x)) :
    weakCoefficientStressPairing (fun a => (hu a).compAddSmul b hr)
        (fun y => A (b + r • y)) X x =
      r ^ 3 * weakCoefficientStressPairing hu A
        (fun z => X (r⁻¹ • (z - b))) (b + r • x) := by
  let Y : E → E := fun z => X (r⁻¹ • (z - b))
  let z := b + r • x
  have hY : Y z = X x := by
    dsimp only [Y, z]
    simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
  have hT : fderiv ℝ X x = r • fderiv ℝ Y z := by
    apply ContinuousLinearMap.ext
    intro w
    have hh := fderiv_comp_affine_inverse_at_image b hr
      hX w
    change fderiv ℝ X x w = r • fderiv ℝ Y z w
    rw [show fderiv ℝ Y z w = r⁻¹ • fderiv ℝ X x w from hh,
      smul_smul, mul_inv_cancel₀ hr, one_smul]
  let V : E →L[ℝ] E :=
    (∑ i : Fin d, (fderiv ℝ Y z (EuclideanSpace.single i 1)) i) • A z -
      (fderiv ℝ Y z).comp (A z) -
      (A z).comp (ContinuousLinearMap.adjoint (fderiv ℝ Y z)) + fderiv ℝ A z (Y z)
  have hV :
      (∑ i : Fin d, (fderiv ℝ X x (EuclideanSpace.single i 1)) i) • A z -
        (fderiv ℝ X x).comp (A z) -
        (A z).comp (ContinuousLinearMap.adjoint (fderiv ℝ X x)) +
        fderiv ℝ (fun y => A (b + r • y)) x (X x) = r • V := by
    rw [hT, fderiv_coefficient_comp_add_smul b r x hA, ← hY]
    simp only [V, smul_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      map_smul, mul_smul, smul_sub, smul_add]
    rfl
  change (∑ a : Fin n, inner ℝ ((hu a).compAddSmul b hr |>.weakGrad x)
    (((∑ i : Fin d, (fderiv ℝ X x (EuclideanSpace.single i 1)) i) • A z -
        (fderiv ℝ X x).comp (A z) -
        (A z).comp (ContinuousLinearMap.adjoint (fderiv ℝ X x)) +
        fderiv ℝ (fun y => A (b + r • y)) x (X x))
      ((hu a).compAddSmul b hr |>.weakGrad x))) =
    r ^ 3 * ∑ a : Fin n, inner ℝ ((hu a).weakGrad z) (V ((hu a).weakGrad z))
  rw [hV]
  simp only [MemW1pWitness.compAddSmul_weakGrad, smul_apply, map_smul,
    real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [z]
  ring

/-- Actual coefficient stationarity is preserved by any nonzero scalar affine
rescaling, on the literal inverse-image source and the same pulled-back witness. -/
theorem IsCoefficientDomainStationary.compAddSmul
    (hΩ : IsOpen Ω) {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    {A : E → E →L[ℝ] E} (h : IsCoefficientDomainStationary hu A)
    (hA : DifferentiableOn ℝ A Ω) (b : E) {r : ℝ} (hr : r ≠ 0) :
    IsCoefficientDomainStationary (fun a => (hu a).compAddSmul b hr)
      (fun y => A (b + r • y)) := by
  intro X hX hXc hXs
  let Y : E → E := fun z => X (r⁻¹ • (z - b))
  have hY : ContDiff ℝ ∞ Y := contDiff_comp_affine_inverse b r hX
  have hYc : HasCompactSupport Y := hasCompactSupport_comp_affine_inverse b hr hXc
  have hYs : tsupport Y ⊆ Ω := tsupport_comp_affine_inverse_subset_of_preimage b hr hXs
  have hsource : (∫ z in Ω, weakCoefficientStressPairing hu A Y z) = 0 :=
    h Y hY hYc hYs
  have htransport : (∫ x in (fun y => b + r • y) ⁻¹' Ω,
      weakCoefficientStressPairing hu A Y (b + r • x)) = 0 := by
    rw [integral_comp_add_smul volume (weakCoefficientStressPairing hu A Y) b hr Ω,
      hsource, smul_zero]
  have hp : IsOpen ((fun y : E => b + r • y) ⁻¹' Ω) := hΩ.preimage (by fun_prop)
  calc
    _ = ∫ x in (fun y => b + r • y) ⁻¹' Ω,
        r ^ 3 * weakCoefficientStressPairing hu A Y (b + r • x) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hp.measurableSet] with x hx
      exact weakCoefficientStressPairing_compAddSmul hu b hr x
        ((hX.differentiable (by simp)) x)
        ((hA _ hx).differentiableAt (hΩ.mem_nhds hx))
    _ = 0 := by rw [integral_const_mul, htransport, mul_zero]

end DeGiorgi
end
