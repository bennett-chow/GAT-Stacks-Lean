/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Operator coefficients in coordinate weak energy

Contract actual scalar Sobolev gradients with a source operator. The identity
recovers the existing Euclidean energy; the perturbation bound has constant one.
Measurable bounded coefficients give L1 densities, actual quadratic ellipticity
gives energy bounds, and compact-test perturbation preserves a specified measure.
No new limit map, measure or defect is extracted.

Source: Chow--Jiang--Naber, Chapter 3, coordinate energy discussion preceding
`rem: 3.1 01292025`, working book V127. For a genuine metric chart the coefficient
is sqrt(det g) times the inverse metric. Constructing that coefficient from the
metric, chart H1/volume transport and metric stationarity remain separate.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi

variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
variable {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The coordinate Dirichlet density contracted with a source operator.
No positivity is imposed in this definition; ellipticity is a separate fact. -/
def weakCoefficientEnergyDensity
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (A : E → E →L[ℝ] E) (x : E) : ℝ :=
  ∑ a : Fin n, inner ℝ ((hu a).weakGrad x) (A x ((hu a).weakGrad x))

/-- The identity coefficient is exactly the unweighted weak energy. -/
theorem weakCoefficientEnergyDensity_id
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (x : E) :
    weakCoefficientEnergyDensity hu (fun _ => ContinuousLinearMap.id ℝ E) x =
      weakEnergyDensity hu x := by
  simp only [weakCoefficientEnergyDensity, ContinuousLinearMap.id_apply,
    real_inner_self_eq_norm_sq, weakEnergyDensity_eq_sum_norm_weakGrad]

/-- Scalar coefficients multiply the actual Euclidean density. -/
theorem weakCoefficientEnergyDensity_smul_id
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (c : E → ℝ) (x : E) :
    weakCoefficientEnergyDensity hu (fun y => c y • ContinuousLinearMap.id ℝ E) x =
      c x * weakEnergyDensity hu x := by
  simp only [weakCoefficientEnergyDensity, smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_right, real_inner_self_eq_norm_sq, Finset.mul_sum,
    weakEnergyDensity_eq_sum_norm_weakGrad]

/-- Coefficient subtraction is actual subtraction of the contracted densities. -/
theorem weakCoefficientEnergyDensity_sub
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (A B : E → E →L[ℝ] E)
    (x : E) :
    weakCoefficientEnergyDensity hu (fun y => A y - B y) x =
      weakCoefficientEnergyDensity hu A x - weakCoefficientEnergyDensity hu B x := by
  simp only [weakCoefficientEnergyDensity, sub_apply, inner_sub_right,
    Finset.sum_sub_distrib]

/-- Operator norm controls the full contraction without a dimension factor. -/
theorem norm_weakCoefficientEnergyDensity_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (A : E → E →L[ℝ] E)
    (x : E) :
    ‖weakCoefficientEnergyDensity hu A x‖ ≤ ‖A x‖ * weakEnergyDensity hu x := by
  rw [weakEnergyDensity_eq_sum_norm_weakGrad, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  calc
    ‖inner ℝ ((hu a).weakGrad x) (A x ((hu a).weakGrad x))‖ ≤
        ‖(hu a).weakGrad x‖ * ‖A x ((hu a).weakGrad x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖(hu a).weakGrad x‖ * (‖A x‖ * ‖(hu a).weakGrad x‖) :=
      mul_le_mul_of_nonneg_left ((A x).le_opNorm _) (norm_nonneg _)
    _ = ‖A x‖ * ‖(hu a).weakGrad x‖ ^ 2 := by ring

/-- The coefficient perturbation estimate retains the exact coordinate witness. -/
theorem norm_weakCoefficientEnergyDensity_sub_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (A B : E → E →L[ℝ] E)
    (x : E) :
    ‖weakCoefficientEnergyDensity hu A x - weakCoefficientEnergyDensity hu B x‖ ≤
      ‖A x - B x‖ * weakEnergyDensity hu x := by
  rw [← weakCoefficientEnergyDensity_sub]
  exact norm_weakCoefficientEnergyDensity_le hu (fun y => A y - B y) x

/-- A genuine lower quadratic-form bound gives the same lower energy bound. -/
theorem mul_weakEnergyDensity_le_weakCoefficientEnergyDensity
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (A : E → E →L[ℝ] E)
    (x : E) {c : ℝ} (hA : ∀ w : E, c * ‖w‖ ^ 2 ≤ inner ℝ w (A x w)) :
    c * weakEnergyDensity hu x ≤ weakCoefficientEnergyDensity hu A x := by
  rw [weakEnergyDensity_eq_sum_norm_weakGrad, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hA ((hu a).weakGrad x)

/-- Positive semidefinite coefficients give a nonnegative actual energy density. -/
theorem weakCoefficientEnergyDensity_nonneg
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (A : E → E →L[ℝ] E)
    (x : E) (hA : ∀ w : E, 0 ≤ inner ℝ w (A x w)) :
    0 ≤ weakCoefficientEnergyDensity hu A x :=
  Finset.sum_nonneg fun a _ => hA ((hu a).weakGrad x)

/-- Closeness to the identity yields the usual two-sided ellipticity estimate. -/
theorem weakCoefficientEnergyDensity_bounds_of_norm_sub_id_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (A : E → E →L[ℝ] E)
    (x : E) {η : ℝ} (hA : ‖A x - ContinuousLinearMap.id ℝ E‖ ≤ η) :
    (1 - η) * weakEnergyDensity hu x ≤ weakCoefficientEnergyDensity hu A x ∧
      weakCoefficientEnergyDensity hu A x ≤ (1 + η) * weakEnergyDensity hu x := by
  have h := norm_weakCoefficientEnergyDensity_sub_le hu A
    (fun _ => ContinuousLinearMap.id ℝ E) x
  rw [weakCoefficientEnergyDensity_id, Real.norm_eq_abs] at h
  have hh := (abs_le.mp (h.trans
    (mul_le_mul_of_nonneg_right hA (weakEnergyDensity_nonneg hu x))))
  constructor <;> nlinarith only [hh.1, hh.2]

/-- Measurable essentially bounded source coefficients contract actual L2 weak
 gradients to an L1 density on every subset of the original source. -/
theorem integrableOn_weakCoefficientEnergyDensity
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {U : Set E} (hU : U ⊆ Ω) {A : E → E →L[ℝ] E}
    (hA : AEStronglyMeasurable A (volume.restrict U)) {C : ℝ}
    (hC : ∀ᵐ x ∂volume.restrict U, ‖A x‖ ≤ C) :
    IntegrableOn (weakCoefficientEnergyDensity hu A) U := by
  apply integrable_finsetSum
  intro a _
  have hg := ((hu a).weakGrad_memLp.mono_measure
    (Measure.restrict_mono hU le_rfl))
  have hc : Continuous (fun p : (E →L[ℝ] E) × E => inner ℝ p.2 (p.1 p.2)) := by
    fun_prop
  have hm := hc.comp_aestronglyMeasurable (hA.prodMk hg.aestronglyMeasurable)
  apply (hg.norm.integrable_sq.const_mul C).mono' hm
  filter_upwards [hC] with x hx
  calc
    ‖inner ℝ ((hu a).weakGrad x) (A x ((hu a).weakGrad x))‖ ≤
        ‖(hu a).weakGrad x‖ * ‖A x ((hu a).weakGrad x)‖ := norm_inner_le_norm _ _
    _ ≤ ‖(hu a).weakGrad x‖ * (C * ‖(hu a).weakGrad x‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    _ = C * ‖(hu a).weakGrad x‖ ^ 2 := by ring

/-- Coefficient energy is independent of the H1 representative and gradient
witness, on the same actual open source. -/
theorem weakCoefficientEnergyDensity_ae_eq (hΩ : IsOpen Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω)
    (huv : u =ᵐ[volume.restrict Ω] v) (A : E → E →L[ℝ] E) :
    weakCoefficientEnergyDensity hu A =ᵐ[volume.restrict Ω]
      weakCoefficientEnergyDensity hv A := by
  have hg (a : Fin n) : (hu a).weakGrad =ᵐ[volume.restrict Ω] (hv a).weakGrad :=
    MemW1pWitness.weakGrad_ae_eq_of_ae_eq (by norm_num) hΩ (Subset.refl Ω)
      (hu a) (hv a) (huv.mono fun x hx => congrArg (fun z => z a) hx)
  filter_upwards [ae_all_iff.mpr hg] with x hx
  exact Finset.sum_congr rfl fun a _ => by rw [hx a]

/-- Restricting the actual witness retains its coefficient energy pointwise. -/
theorem weakCoefficientEnergyDensity_restrict {U : Set E}
    (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) (A : E → E →L[ℝ] E) :
    weakCoefficientEnergyDensity (fun a => (hu a).restrict hU hUΩ) A =
      weakCoefficientEnergyDensity hu A := rfl

/-- A bounded measurable test sees only the operator perturbation times the
actual local flat energy. No finiteness of the ambient volume is needed. -/
theorem norm_integral_weakCoefficientEnergyDensity_sub_flat_le
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {U : Set E} (hU : U ⊆ Ω) {A : E → E →L[ℝ] E}
    (hA : AEStronglyMeasurable A (volume.restrict U))
    {η : ℝ}
    (hclose : ∀ᵐ x ∂volume.restrict U,
      ‖A x - ContinuousLinearMap.id ℝ E‖ ≤ η)
    {φ : E → ℝ} (hφ : AEStronglyMeasurable φ (volume.restrict U))
    {M : ℝ} (hM : 0 ≤ M) (hφbound : ∀ᵐ x ∂volume.restrict U, ‖φ x‖ ≤ M) :
    ‖(∫ x in U, weakCoefficientEnergyDensity hu A x * φ x) -
        ∫ x in U, weakEnergyDensity hu x * φ x‖ ≤
      M * η * ∫ x in U, weakEnergyDensity hu x := by
  have hnorm : ∀ᵐ x ∂volume.restrict U, ‖A x‖ ≤ η + 1 := by
    filter_upwards [hclose] with x hx
    calc
      ‖A x‖ ≤ ‖A x - ContinuousLinearMap.id ℝ E‖ +
          ‖ContinuousLinearMap.id ℝ E‖ := norm_le_norm_sub_add _ _
      _ ≤ η + 1 := add_le_add hx ContinuousLinearMap.norm_id_le
  have hflat := (integrable_weakEnergyDensity hu).mono_set hU
  have hcoeff := integrableOn_weakCoefficientEnergyDensity hu hU hA hnorm
  rw [← integral_sub (hcoeff.mul_bdd hφ hφbound) (hflat.mul_bdd hφ hφbound)]
  calc
    _ ≤ ∫ x in U, (M * η) * weakEnergyDensity hu x := by
      apply norm_integral_le_of_norm_le (hflat.const_mul (M * η))
      filter_upwards [hclose, hφbound] with x hx hφx
      have hpoint := norm_weakCoefficientEnergyDensity_sub_le hu A
        (fun _ => ContinuousLinearMap.id ℝ E) x
      rw [weakCoefficientEnergyDensity_id] at hpoint
      rw [← sub_mul, norm_mul]
      calc
        _ ≤ ‖weakCoefficientEnergyDensity hu A x - weakEnergyDensity hu x‖ * M :=
          mul_le_mul_of_nonneg_left hφx (norm_nonneg _)
        _ ≤ (η * weakEnergyDensity hu x) * M :=
          mul_le_mul_of_nonneg_right (hpoint.trans
            (mul_le_mul_of_nonneg_right hx (weakEnergyDensity_nonneg hu x))) hM
        _ = (M * η) * weakEnergyDensity hu x := by ring
    _ = M * η * ∫ x in U, weakEnergyDensity hu x := integral_const_mul _ _

/-- Locally uniform operator convergence to the identity preserves every supplied
compact-test limit, including its singular part. The same measure is retained;
no measure or tangent map is extracted. Domains and target dimensions may vary. -/
theorem tendsto_coefficient_energy_tests_of_flat_tests
    {ι : Type*} {l : Filter ι}
    {source : ι → Set (EuclideanSpace ℝ (Fin d))} {targetDim : ι → ℕ}
    {us : ∀ i, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (targetDim i))}
    (hus : ∀ i a, MemW1pWitness 2 (fun x => us i x a) (source i))
    {U : Set (EuclideanSpace ℝ (Fin d))}
    (hsource : ∀ᶠ i in l, U ⊆ source i)
    {A : ι → E → E →L[ℝ] E}
    (hA : ∀ i, AEStronglyMeasurable (A i) (volume.restrict U))
    {η : ι → ℝ} (hη : ∀ i, 0 ≤ η i) (hηlim : Tendsto η l (𝓝 0))
    (hclose : ∀ᶠ i in l, ∀ᵐ x ∂volume.restrict U,
      ‖A i x - ContinuousLinearMap.id ℝ E‖ ≤ η i)
    {B : ℝ} (henergy : ∀ᶠ i in l, (∫ x in U, weakEnergyDensity (hus i) x) ≤ B)
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    (hflat : ∀ φ : C_c(E, ℝ), tsupport φ ⊆ U →
      Tendsto (fun i => ∫ x in U, weakEnergyDensity (hus i) x * φ x) l
        (𝓝 (∫ x, φ x ∂μ))) :
    ∀ φ : C_c(E, ℝ), tsupport φ ⊆ U →
      Integrable φ μ ∧
        Tendsto (fun i => ∫ x in U, weakCoefficientEnergyDensity (hus i) (A i) x * φ x)
          l (𝓝 (∫ x, φ x ∂μ)) := by
  intro φ hφU
  refine ⟨φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport, ?_⟩
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound : ∀ x, ‖φ x‖ ≤ C := fun x => (hM x).trans (le_max_left _ _)
  have herror : ∀ᶠ i in l,
      ‖(∫ x in U, weakCoefficientEnergyDensity (hus i) (A i) x * φ x) -
          ∫ x in U, weakEnergyDensity (hus i) x * φ x‖ ≤ C * η i * B := by
    filter_upwards [hsource, hclose, henergy] with i hUi hAi hEi
    exact (norm_integral_weakCoefficientEnergyDensity_sub_flat_le (hus i) hUi (hA i)
      hAi φ.continuous.aestronglyMeasurable hC (Eventually.of_forall hbound)).trans
      (mul_le_mul_of_nonneg_left hEi (mul_nonneg hC (hη i)))
  have hz := squeeze_zero_norm' herror (by
    simpa only [mul_zero, zero_mul] using (hηlim.const_mul C).mul_const B)
  have hh := hz.add (hflat φ hφU)
  simpa only [sub_add_cancel, zero_add] using hh

end DeGiorgi
