/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.DomainStationarity
import Mathlib.Analysis.InnerProductSpace.Adjoint

import HarmonicMaps.Analysis.Sobolev.CoefficientEnergy

/-!
# Coordinate coefficient stationarity and its flat residual

The full coefficient variation contracts actual Sobolev gradients, both cross
terms and the actual derivative DA[X]. Compact support and C1 coefficients give
integrability. The identity coefficient is exactly ordinary domain stationarity;
the flat residual is controlled by (d+2)||A-I||||DX||+||DA||||X||.

Source: Chow--Jiang--Naber, Chapter 3, coordinate discussion following
`e:stationary_integrated` and before `c:stationary:directional_virial`, V128.
The book's classical flow differentiation motivates this literal equation;
this module does not formalize that flow differentiation or a metric chart.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
local notation "E" => EuclideanSpace ℝ (Fin d)

private def coefficientVariation (A : E →L[ℝ] E)
    (D : E →L[ℝ] E →L[ℝ] E) (v : E) (T : E →L[ℝ] E) : E →L[ℝ] E :=
  (∑ i : Fin d, (T (EuclideanSpace.single i 1)) i) • A - T.comp A -
    A.comp (ContinuousLinearMap.adjoint T) + D v

private theorem norm_coordinate_trace_le (T : E →L[ℝ] E) :
    ‖∑ i : Fin d, (T (EuclideanSpace.single i 1)) i‖ ≤ (d : ℝ) * ‖T‖ := by
  calc
    _ ≤ ∑ i : Fin d, ‖(T (EuclideanSpace.single i 1)) i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact (PiLp.norm_apply_le _ i).trans (by
        simpa only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one] using
          T.le_opNorm (EuclideanSpace.single i 1))
    _ = (d : ℝ) * ‖T‖ := by simp

private theorem norm_coefficientVariation_le (A : E →L[ℝ] E)
    (D : E →L[ℝ] E →L[ℝ] E) (v : E) (T : E →L[ℝ] E) :
    ‖coefficientVariation A D v T‖ ≤
      ((d : ℝ) + 2) * ‖A‖ * ‖T‖ + ‖D‖ * ‖v‖ := by
  unfold coefficientVariation
  calc
    _ ≤ ‖(∑ i : Fin d, (T (EuclideanSpace.single i 1)) i) • A -
        T.comp A - A.comp (ContinuousLinearMap.adjoint T)‖ + ‖D v‖ := norm_add_le _ _
    _ ≤ (‖(∑ i : Fin d, (T (EuclideanSpace.single i 1)) i) • A - T.comp A‖ +
        ‖A.comp (ContinuousLinearMap.adjoint T)‖) + ‖D v‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ ‖(∑ i : Fin d, (T (EuclideanSpace.single i 1)) i) • A‖ +
        ‖T.comp A‖ + ‖A.comp (ContinuousLinearMap.adjoint T)‖ + ‖D v‖ :=
      add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
    _ ≤ ((d : ℝ) * ‖T‖) * ‖A‖ + ‖T‖ * ‖A‖ + ‖A‖ * ‖T‖ +
        ‖D‖ * ‖v‖ := by
      rw [norm_smul]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (norm_coordinate_trace_le T) (norm_nonneg A))
        (T.opNorm_comp_le A)) (by
          simpa only [LinearIsometryEquiv.norm_map] using
            A.opNorm_comp_le (ContinuousLinearMap.adjoint T))) (D.le_opNorm v)
    _ = _ := by ring

private theorem coefficientVariation_sub_id (A : E →L[ℝ] E)
    (D : E →L[ℝ] E →L[ℝ] E) (v : E) (T : E →L[ℝ] E) :
    coefficientVariation A D v T -
        coefficientVariation (ContinuousLinearMap.id ℝ E) 0 v T =
      coefficientVariation (A - ContinuousLinearMap.id ℝ E) D v T := by
  ext w j
  simp only [coefficientVariation, sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_apply,
    map_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul]
  ring

/-- The literal coordinate domain variation of coefficient energy. Both
cross terms are present; the last term is the actual coefficient derivative. -/
def weakCoefficientStressPairing
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : E → E →L[ℝ] E) (X : E → E) (x : E) : ℝ :=
  weakCoefficientEnergyDensity hu
    (fun y => coefficientVariation (A y) (fderiv ℝ A y) (X y) (fderiv ℝ X y)) x

private theorem coefficientVariation_flat_density
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x : E) (v : E)
    (T : E →L[ℝ] E) :
    weakCoefficientEnergyDensity hu
        (fun _ => coefficientVariation (ContinuousLinearMap.id ℝ E) 0 v T) x =
      weakEnergyDensity hu x * (∑ i : Fin d, (T (EuclideanSpace.single i 1)) i) -
        2 * ∑ a : Fin n, inner ℝ ((hu a).weakGrad x) (T ((hu a).weakGrad x)) := by
  have hadj (w : E) : inner ℝ w (ContinuousLinearMap.adjoint T w) =
      inner ℝ w (T w) := by
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  simp only [weakCoefficientEnergyDensity, coefficientVariation,
    sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, zero_apply, add_zero, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hadj,
    Finset.sum_sub_distrib, ← Finset.mul_sum, weakEnergyDensity_eq_sum_norm_weakGrad]
  ring

private theorem inner_operator_coordinate_sum (g : E) (T : E →L[ℝ] E) :
    inner ℝ g (T g) = ∑ i : Fin d, ∑ j : Fin d,
      g i * g j * (T (EuclideanSpace.single i 1)) j := by
  have hrepr : (∑ i : Fin d, g i • EuclideanSpace.single i 1) = g := by
    ext j
    simp [Pi.single_apply]
  have hT : T g = ∑ i : Fin d, g i • T (EuclideanSpace.single i 1) := by
    calc
      T g = T (∑ i : Fin d, g i • EuclideanSpace.single i 1) :=
        congrArg T hrepr.symm
      _ = _ := by simp only [map_sum, map_smul]
  rw [hT, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Pi.star_apply, star_trivial, PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem flat_stress_coordinate_contraction
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x : E)
    (T : E →L[ℝ] E) :
    (∑ i : Fin d, ∑ j : Fin d,
      weakStressEnergy hu x i j * (T (EuclideanSpace.single i 1)) j) =
      weakEnergyDensity hu x * (∑ i : Fin d, (T (EuclideanSpace.single i 1)) i) -
        2 * ∑ a : Fin n, inner ℝ ((hu a).weakGrad x) (T ((hu a).weakGrad x)) := by
  simp only [weakStressEnergy, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.mul_sum]
  · simp_rw [inner_operator_coordinate_sum]
    simp only [EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Pi.star_apply, star_trivial, weakGradientColumn,
      Finset.sum_mul, Finset.mul_sum]
    rw [show (∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin n,
        2 * ((hu a).weakGrad x j * (hu a).weakGrad x i) *
          (T (EuclideanSpace.single i 1)) j) =
        ∑ a : Fin n, ∑ i : Fin d, ∑ j : Fin d,
          2 * ((hu a).weakGrad x j * (hu a).weakGrad x i) *
            (T (EuclideanSpace.single i 1)) j by
      calc
        _ = ∑ i : Fin d, ∑ a : Fin n, ∑ j : Fin d,
            2 * ((hu a).weakGrad x j * (hu a).weakGrad x i) *
              (T (EuclideanSpace.single i 1)) j := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- Exact flat specialization, with the existing ordering of the stress indices. -/
theorem weakCoefficientStressPairing_id
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (X : E → E) (x : E) :
    weakCoefficientStressPairing hu (fun _ => ContinuousLinearMap.id ℝ E) X x =
      ∑ i : Fin d, ∑ j : Fin d, weakStressEnergy hu x i j *
        (fderiv ℝ X x (EuclideanSpace.single i 1)) j := by
  change weakCoefficientEnergyDensity hu (fun _ => coefficientVariation
    (ContinuousLinearMap.id ℝ E) (fderiv ℝ (fun _ : E =>
      ContinuousLinearMap.id ℝ E) x) (X x) (fderiv ℝ X x)) x = _
  rw [fderiv_const_apply]
  exact (coefficientVariation_flat_density hu x (X x) (fderiv ℝ X x)).trans
    (flat_stress_coordinate_contraction hu x (fderiv ℝ X x)).symm

/-- Pointwise perturbation of the flat stress pairing. The coefficient derivative
is retained separately from the coefficient error. -/
theorem norm_weakCoefficientStressPairing_sub_flat_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : E → E →L[ℝ] E) (X : E → E) (x : E) :
    ‖weakCoefficientStressPairing hu A X x -
        weakCoefficientStressPairing hu (fun _ => ContinuousLinearMap.id ℝ E) X x‖ ≤
      (((d : ℝ) + 2) * ‖A x - ContinuousLinearMap.id ℝ E‖ * ‖fderiv ℝ X x‖ +
        ‖fderiv ℝ A x‖ * ‖X x‖) * weakEnergyDensity hu x := by
  let V : E →L[ℝ] E :=
    coefficientVariation (A x) (fderiv ℝ A x) (X x) (fderiv ℝ X x)
  let V₀ : E →L[ℝ] E :=
    coefficientVariation (ContinuousLinearMap.id ℝ E) 0 (X x) (fderiv ℝ X x)
  have hflat : weakCoefficientStressPairing hu
      (fun _ => ContinuousLinearMap.id ℝ E) X x =
      weakCoefficientEnergyDensity hu (fun _ => V₀) x := by
    change weakCoefficientEnergyDensity hu (fun _ => coefficientVariation
      (ContinuousLinearMap.id ℝ E) (fderiv ℝ (fun _ : E =>
        ContinuousLinearMap.id ℝ E) x) (X x) (fderiv ℝ X x)) x = _
    rw [fderiv_const_apply]
  rw [hflat]
  change ‖weakCoefficientEnergyDensity hu (fun _ => V) x -
      weakCoefficientEnergyDensity hu (fun _ => V₀) x‖ ≤ _
  have he : ‖weakCoefficientEnergyDensity hu (fun _ => V) x -
      weakCoefficientEnergyDensity hu (fun _ => V₀) x‖ ≤
      ‖V - V₀‖ * weakEnergyDensity hu x :=
    norm_weakCoefficientEnergyDensity_sub_le hu (fun _ => V) (fun _ => V₀) x
  have hv : ‖V - V₀‖ ≤
      ((d : ℝ) + 2) * ‖A x - ContinuousLinearMap.id ℝ E‖ * ‖fderiv ℝ X x‖ +
        ‖fderiv ℝ A x‖ * ‖X x‖ := by
    dsimp only [V, V₀]
    rw [coefficientVariation_sub_id]
    exact norm_coefficientVariation_le
      (A x - ContinuousLinearMap.id ℝ E) (fderiv ℝ A x) (X x) (fderiv ℝ X x)
  exact he.trans (mul_le_mul_of_nonneg_right hv (weakEnergyDensity_nonneg hu x))

private theorem weakCoefficientStressPairing_eq_zero_off_support
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : E → E →L[ℝ] E) {X : E → E} {x : E} (hx : x ∉ tsupport X) :
    weakCoefficientStressPairing hu A X x = 0 := by
  have hX : X x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hV : coefficientVariation (A x) (fderiv ℝ A x) (X x) (fderiv ℝ X x) = 0 := by
    suffices hz : (0 : ℝ) • A x = 0 by
      simpa [coefficientVariation, hX, fderiv_of_notMem_tsupport ℝ hx] using hz
    exact zero_smul ℝ (A x)
  change weakCoefficientEnergyDensity hu (fun _ =>
    coefficientVariation (A x) (fderiv ℝ A x) (X x) (fderiv ℝ X x)) x = 0
  rw [hV]
  simp [weakCoefficientEnergyDensity]

private theorem continuousOn_coefficientVariation_field {A : E → E →L[ℝ] E}
    {X : E → E} (hA : ContDiffOn ℝ 1 A Ω) (hΩ : IsOpen Ω)
    (hX : ContDiff ℝ ∞ X) :
    ContinuousOn (fun y => coefficientVariation (A y) (fderiv ℝ A y)
      (X y) (fderiv ℝ X y)) Ω := by
  have hT := hX.continuous_fderiv (by simp)
  have htrace : Continuous (fun y => ∑ i : Fin d,
      (fderiv ℝ X y (EuclideanSpace.single i 1)) i) := by
    fun_prop
  have hadj : Continuous (fun y => ContinuousLinearMap.adjoint (fderiv ℝ X y)) :=
    ContinuousLinearMap.adjoint.continuous.comp hT
  exact ((htrace.continuousOn.smul hA.continuousOn).sub
    (hT.continuousOn.clm_comp hA.continuousOn) |>.sub
    (hA.continuousOn.clm_comp hadj.continuousOn)).add
    ((hA.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply hX.continuous.continuousOn)

/-- The coefficient stress of every admissible smooth compact test is integrable.
Only local C1 regularity of the coefficient and actual H1 energy are used. -/
theorem integrableOn_weakCoefficientStressPairing
    (hΩ : IsOpen Ω) (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {A : E → E →L[ℝ] E} (hA : ContDiffOn ℝ 1 A Ω)
    {X : E → E} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (hXs : tsupport X ⊆ Ω) :
    IntegrableOn (weakCoefficientStressPairing hu A X) Ω := by
  let V := fun y => coefficientVariation (A y) (fderiv ℝ A y) (X y) (fderiv ℝ X y)
  have hV : ContinuousOn V (tsupport X) :=
    (continuousOn_coefficientVariation_field hA hΩ hX).mono hXs
  obtain ⟨C, hC⟩ := hXc.isCompact.exists_bound_of_continuousOn hV
  have hi := integrableOn_weakCoefficientEnergyDensity hu hXs
    (hV.aestronglyMeasurable (isClosed_tsupport X).measurableSet)
    (ae_restrict_of_forall_mem (isClosed_tsupport X).measurableSet hC)
  apply hi.of_forall_sdiff_eq_zero hΩ.measurableSet
  intro x hx
  exact weakCoefficientStressPairing_eq_zero_off_support hu A hx.2

/-- Literal coordinate coefficient stationarity, using the actual derivative of
A. This definition makes no assertion that A is induced by a metric chart. -/
def IsCoefficientDomainStationary
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (A : E → E →L[ℝ] E) : Prop :=
  ∀ X : E → E, ContDiff ℝ ∞ X → HasCompactSupport X → tsupport X ⊆ Ω →
    (∫ x in Ω, weakCoefficientStressPairing hu A X x) = 0

/-- The literal coefficient equation reduces exactly to Euclidean domain
stationarity for the identity coefficient. -/
theorem isCoefficientDomainStationary_id_iff
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) :
    IsCoefficientDomainStationary hu (fun _ => ContinuousLinearMap.id ℝ E) ↔
      IsDomainStationary hu := by
  simp only [IsCoefficientDomainStationary, IsDomainStationary,
    weakCoefficientStressPairing_id]

/-- A literal coefficient-stationary identity gives a quantitative flat residual.
The energy is integrated only over the actual compact support of the test. -/
theorem IsCoefficientDomainStationary.norm_integral_flat_stress_le
    (hΩ : IsOpen Ω) {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    {A : E → E →L[ℝ] E} (hstat : IsCoefficientDomainStationary hu A)
    (hA : ContDiffOn ℝ 1 A Ω)
    {X : E → E} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X)
    (hXs : tsupport X ⊆ Ω) {η ζ M₀ M₁ : ℝ}
    (hη : 0 ≤ η) (hζ : 0 ≤ ζ)
    (hclose : ∀ x ∈ tsupport X, ‖A x - ContinuousLinearMap.id ℝ E‖ ≤ η)
    (hDA : ∀ x ∈ tsupport X, ‖fderiv ℝ A x‖ ≤ ζ)
    (hXbound : ∀ x ∈ tsupport X, ‖X x‖ ≤ M₀)
    (hDXbound : ∀ x ∈ tsupport X, ‖fderiv ℝ X x‖ ≤ M₁) :
    ‖∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        weakStressEnergy hu x i j *
          (fderiv ℝ X x (EuclideanSpace.single i 1)) j‖ ≤
      (((d : ℝ) + 2) * η * M₁ + ζ * M₀) *
        ∫ x in tsupport X, weakEnergyDensity hu x := by
  let C : ℝ := ((d : ℝ) + 2) * η * M₁ + ζ * M₀
  have hcoeff := integrableOn_weakCoefficientStressPairing hΩ hu hA hX hXc hXs
  have hflat := integrableOn_weakCoefficientStressPairing hΩ hu
    (show ContDiffOn ℝ 1 (fun _ => ContinuousLinearMap.id ℝ E) Ω from
      contDiffOn_const) hX hXc hXs
  have hzero := hstat X hX hXc hXs
  have hpoint (x : E) (hx : x ∈ tsupport X) :
      ‖weakCoefficientStressPairing hu A X x -
        weakCoefficientStressPairing hu (fun _ => ContinuousLinearMap.id ℝ E) X x‖ ≤
        C * weakEnergyDensity hu x := by
    apply (norm_weakCoefficientStressPairing_sub_flat_le hu A X x).trans
    apply mul_le_mul_of_nonneg_right _ (weakEnergyDensity_nonneg hu x)
    apply add_le_add
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hclose x hx) (by positivity))
        (hDXbound x hx) (norm_nonneg _) (mul_nonneg (by positivity) hη)
    · exact mul_le_mul (hDA x hx) (hXbound x hx) (norm_nonneg _) hζ
  have hi := (integrable_weakEnergyDensity hu).mono_set hXs
  have hbound : ‖∫ x in tsupport X,
      weakCoefficientStressPairing hu A X x -
        weakCoefficientStressPairing hu (fun _ => ContinuousLinearMap.id ℝ E) X x‖ ≤
      C * ∫ x in tsupport X, weakEnergyDensity hu x := by
    calc
      _ ≤ ∫ x in tsupport X, C * weakEnergyDensity hu x :=
        norm_integral_le_of_norm_le (hi.const_mul C)
          (ae_restrict_of_forall_mem (isClosed_tsupport X).measurableSet hpoint)
      _ = _ := integral_const_mul _ _
  have heq : (∫ x in Ω,
      weakCoefficientStressPairing hu A X x -
        weakCoefficientStressPairing hu (fun _ => ContinuousLinearMap.id ℝ E) X x) =
      ∫ x in tsupport X,
        weakCoefficientStressPairing hu A X x -
          weakCoefficientStressPairing hu (fun _ => ContinuousLinearMap.id ℝ E) X x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hXs
    intro x hx
    rw [weakCoefficientStressPairing_eq_zero_off_support hu A hx.2,
      weakCoefficientStressPairing_eq_zero_off_support hu
        (fun _ => ContinuousLinearMap.id ℝ E) hx.2, sub_self]
  rw [← heq, integral_sub hcoeff hflat, hzero, zero_sub, norm_neg] at hbound
  simpa only [weakCoefficientStressPairing_id] using hbound

end DeGiorgi
end
