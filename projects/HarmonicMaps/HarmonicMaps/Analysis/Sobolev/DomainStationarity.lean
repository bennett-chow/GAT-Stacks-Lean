/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.WeakEnergy
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Distributional domain stationarity

The input is a genuine coordinate Sobolev map and the vanishing of its
stress-energy pairing with compactly supported smooth domain vector fields.
The stationary condition is invariant under a.e. equality and restricts to open
subdomains. Testing with `η(x) • (x - a)` gives the virial identity that precedes
weighted energy monotonicity. Rank-one weighted tests give the directional
virial identity used to retain directional energy in weak limits.

This file does not identify domain stationarity with the target harmonic-map
equation, nor does it prove the first-variation equivalence for domain
reparametrizations. Those are separate mathematical statements.

Source: Chow--Jiang--Naber, `Chapter3.tex`, `e:stationary_integrated`, and
`Chapter4.tex`, proof of `t:monotonicity_weighted_density`, snapshot
`received-2026-10-23`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Distributional domain stationarity: the stress-energy tensor pairs to zero with every smooth
compactly supported domain variation. -/
def IsDomainStationary (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω) : Prop :=
  ∀ X : E → E, ContDiff ℝ ∞ X → HasCompactSupport X → tsupport X ⊆ Ω →
    (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
      weakStressEnergy hu x i j * (fderiv ℝ X x (EuclideanSpace.single i 1)) j) = 0

/-- Every component of the stress-energy test pairing is integrable. -/
theorem integrable_weakStressEnergy_mul_fderiv
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {X : E → E} (hX : ContDiff ℝ ∞ X) (hXc : HasCompactSupport X) (i j : Fin d) :
    IntegrableOn (fun x => weakStressEnergy hu x i j *
      (fderiv ℝ X x (EuclideanSpace.single i 1)) j) Ω := by
  have hc : Continuous (fun x => (fderiv ℝ X x (EuclideanSpace.single i 1)) j) :=
    (EuclideanSpace.proj j).continuous.comp
      ((hX.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hs : HasCompactSupport (fun x => (fderiv ℝ X x (EuclideanSpace.single i 1)) j) :=
    (hXc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).comp_left
      (g := EuclideanSpace.proj j) (map_zero _)
  exact (integrable_weakStressEnergy hu i j).locallyIntegrable
    |>.integrable_smul_right_of_hasCompactSupport hc hs

/-- Domain stationarity depends only on the a.e. class of the map, not its representative or
weak-gradient witnesses. -/
theorem IsDomainStationary.congr_ae (hΩ : IsOpen Ω)
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    {hv : ∀ a, MemW1pWitness 2 (fun x => v x a) Ω}
    (huv : u =ᵐ[volume.restrict Ω] v) (h : IsDomainStationary hu) :
    IsDomainStationary hv := by
  intro X hX hXc hXs
  rw [← h X hX hXc hXs]
  apply integral_congr_ae
  filter_upwards [weakStressEnergy_ae_eq hΩ hu hv huv] with x hx
  simp only [hx]

/-- Distributional domain stationarity restricts to every open subdomain. -/
theorem IsDomainStationary.restrict (hΩ : MeasurableSet Ω)
    {U : Set E} (hU : IsOpen U) (hUΩ : U ⊆ Ω)
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu) :
    IsDomainStationary (fun a => MemW1pWitness.restrict hU hUΩ (hu a)) := by
  intro X hX hXc hXs
  have heq := h X hX hXc (hXs.trans hUΩ)
  change (∫ x in U, ∑ i : Fin d, ∑ j : Fin d,
    weakStressEnergy hu x i j * (fderiv ℝ X x (EuclideanSpace.single i 1)) j) = 0
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hUΩ] at heq
  · exact heq
  · intro x hx
    have hn : x ∉ tsupport X := fun hxs => hx.2 (hXs hxs)
    rw [fderiv_of_notMem_tsupport ℝ hn]
    simp

/-- Pointwise stress contraction for a differentiable weighted position vector. -/
theorem weakStressEnergy_virial_integrand
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    {η : E → ℝ} {x : E} (hη : DifferentiableAt ℝ η x) (a : E) :
    (∑ i : Fin d, ∑ j : Fin d, weakStressEnergy hu x i j *
      (fderiv ℝ (fun y => η y • (y - a)) x (EuclideanSpace.single i 1)) j) =
    weakEnergyDensity hu x * (((d : ℝ) - 2) * η x + fderiv ℝ η x (x - a)) -
      2 * inner ℝ (weakDifferential hu x (gradient η x)) (weakDifferential hu x (x - a)) := by
  have hgrad (i : Fin d) : (gradient η x) i =
      fderiv ℝ η x (EuclideanSpace.single i 1) := by
    simpa only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul] using
      (inner_gradient_left (f := η) (x := x) (y := EuclideanSpace.single i 1))
  have hD (i j : Fin d) :
      (fderiv ℝ (fun y => η y • (y - a)) x (EuclideanSpace.single i 1)) j =
        (if i = j then η x else 0) + (gradient η x) i * (x - a) j := by
    have hh := hη.hasFDerivAt.smul ((hasFDerivAt_id x).sub_const a)
    change HasFDerivAt (fun y => η y • (y - a)) _ x at hh
    rw [hh.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ← hgrad]
    split_ifs <;> simp_all
  simp_rw [hD, mul_add, Finset.sum_add_distrib]
  have hdiag : (∑ i : Fin d, ∑ j : Fin d,
      weakStressEnergy hu x i j * (if i = j then η x else 0)) =
      η x * (((d : ℝ) - 2) * weakEnergyDensity hu x) := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.sum_mul, sum_weakStressEnergy_diag]
    ring
  rw [hdiag]
  have hoff := sum_weakStressEnergy_mul_coord hu x (gradient η x) (x - a)
  simp_rw [mul_assoc] at hoff
  rw [hoff, inner_gradient_left]
  ring

/-- Testing with `η(x) • (x - a)` gives the virial identity. The classical derivatives
belong to the test function; the map is only Sobolev. -/
theorem IsDomainStationary.integral_virial
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (a : E) :
    (∫ x in Ω, weakEnergyDensity hu x *
      (((d : ℝ) - 2) * η x + fderiv ℝ η x (x - a)) -
      2 * inner ℝ (weakDifferential hu x (gradient η x))
        (weakDifferential hu x (x - a))) = 0 := by
  have htest := h (fun x => η x • (x - a))
    (hη.smul (contDiff_id.sub contDiff_const)) hηc.smul_right
    ((tsupport_smul_subset_left η (fun x => x - a)).trans hηs)
  rw [← htest]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (weakStressEnergy_virial_integrand hu (hη.differentiable (by simp) x) a).symm
private theorem weakStressEnergy_directional_virial_integrand
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    {η : E → ℝ} {x : E} (hη : DifferentiableAt ℝ η x) (a v : E) :
    (∑ i : Fin d, ∑ j : Fin d, weakStressEnergy hu x i j *
      (fderiv ℝ (fun y => (η y * inner ℝ (y - a) v) • v) x
        (EuclideanSpace.single i 1)) j) =
    weakEnergyDensity hu x *
      (η x * ‖v‖ ^ 2 + inner ℝ (x - a) v * fderiv ℝ η x v) -
      2 * η x * ‖weakDifferential hu x v‖ ^ 2 -
      2 * inner ℝ (x - a) v *
        inner ℝ (weakDifferential hu x (gradient η x)) (weakDifferential hu x v) := by
  have hgrad (i : Fin d) : (gradient η x) i =
      fderiv ℝ η x (EuclideanSpace.single i 1) := by
    simpa only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      using inner_gradient_left (f := η) (x := x) (y := EuclideanSpace.single i 1)
  have hlin : HasFDerivAt (fun y : E => inner ℝ (y - a) v) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a) using 1
    · funext y
      exact real_inner_comm _ _
    · simp
  have hD (i j : Fin d) :
      (fderiv ℝ (fun y => (η y * inner ℝ (y - a) v) • v) x
        (EuclideanSpace.single i 1)) j =
      (η x * v i + inner ℝ (x - a) v * (gradient η x) i) * v j := by
    have hh := (hη.hasFDerivAt.mul hlin).smul_const v
    change HasFDerivAt (fun y => (η y * inner ℝ (y - a) v) • v) _ x at hh
    rw [hh.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, add_apply,
      smul_apply, PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul, ← hgrad]
  calc
    _ = η x * (∑ i : Fin d, ∑ j : Fin d,
        weakStressEnergy hu x i j * v i * v j) +
      inner ℝ (x - a) v * (∑ i : Fin d, ∑ j : Fin d,
        weakStressEnergy hu x i j * (gradient η x) i * v j) := by
      simp_rw [hD]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [sum_weakStressEnergy_mul_coord hu x v v,
        sum_weakStressEnergy_mul_coord hu x (gradient η x) v]
      simp only [real_inner_self_eq_norm_sq, inner_gradient_left]
      ring

/-- Testing actual domain stationarity with
`η(y) * ⟪y - a, v⟫ • v` gives a rank-one virial identity.
The direction is arbitrary, including zero; derivatives of `η` are classical,
while all map derivatives are the given actual weak differential. -/
theorem IsDomainStationary.integral_directional_virial
    {hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω}
    (h : IsDomainStationary hu) {η : E → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (a v : E) :
    (∫ x in Ω, weakEnergyDensity hu x *
      (η x * ‖v‖ ^ 2 + inner ℝ (x - a) v * fderiv ℝ η x v) -
      2 * η x * ‖weakDifferential hu x v‖ ^ 2 -
      2 * inner ℝ (x - a) v *
        inner ℝ (weakDifferential hu x (gradient η x)) (weakDifferential hu x v)) = 0 := by
  have hscalar : ContDiff ℝ ∞ (fun y : E => η y * inner ℝ (y - a) v) :=
    hη.mul ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const)
  have hscalarc : HasCompactSupport (fun y : E => η y * inner ℝ (y - a) v) :=
    hηc.mul_right
  have hscalars : tsupport (fun y : E => η y * inner ℝ (y - a) v) ⊆ Ω :=
    tsupport_mul_subset_left.trans hηs
  have htest := h (fun y => (η y * inner ℝ (y - a) v) • v)
    (hscalar.smul_const v) hscalarc.smul_right
    ((tsupport_smul_subset_left (fun y => η y * inner ℝ (y - a) v)
      (fun _ => v)).trans hscalars)
  rw [← htest]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    (weakStressEnergy_directional_virial_integrand hu
      (hη.differentiable (by simp) x) a v).symm

end DeGiorgi
