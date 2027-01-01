/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergy
import HarmonicMaps.Analysis.Sobolev.ClassicalEnergy
import HarmonicMaps.MeasureTheory.Affine
/-!
# Scale invariance of weighted and regularized energies

The weak derivative chain rule and exact affine change of variables cancel the
spatial Jacobian against the energy's normalization. The identities hold for an
arbitrary real profile, without adding stationarity or smoothness assumptions.
Regularized energies and their suprema also respect open source restrictions
when the whole family of query balls is retained.
-/

open MeasureTheory Set Metric
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
/-- Weighted Dirichlet energy is invariant under matching positive space/radius scaling. -/
theorem weightedDirichletEnergy_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (φ : ℝ → ℝ) (b a : E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    weightedDirichletEnergy (fun j => (hu j).compAddSmul b hr.ne') φ a s =
      weightedDirichletEnergy hu φ (b + r • a) (r * s) := by
  have harg (x : E) : ‖b + r • x - (b + r • a)‖ ^ 2 / (2 * (r * s) ^ 2) =
      ‖x - a‖ ^ 2 / (2 * s ^ 2) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hr.le]
    field_simp
  let f : E → ℝ := fun z => weakEnergyDensity hu z *
    φ (‖z - (b + r • a)‖ ^ 2 / (2 * (r * s) ^ 2))
  have hint : (∫ x in (fun y => b + r • y) ⁻¹' Ω,
      weakEnergyDensity (fun j => (hu j).compAddSmul b hr.ne') x *
        φ (‖x - a‖ ^ 2 / (2 * s ^ 2))) =
      r ^ 2 * |(r ^ d)⁻¹| * ∫ z in Ω, f z := by
    simp_rw [weakEnergyDensity_compAddSmul, mul_assoc]
    rw [integral_const_mul]
    have he : (fun x => weakEnergyDensity hu (b + r • x) *
        φ (‖x - a‖ ^ 2 / (2 * s ^ 2))) = fun x => f (b + r • x) := by
      funext x
      simp only [f, harg]
    rw [he, integral_comp_add_smul volume f b hr.ne' Ω, finrank_euclideanSpace_fin,
      smul_eq_mul, ← mul_assoc]
  unfold weightedDirichletEnergy
  rw [hint]
  have hc : s ^ (2 - (d : ℝ)) * (r ^ 2 * |(r ^ d)⁻¹|) = (r * s) ^ (2 - (d : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr d)), Real.mul_rpow hr.le hs.le,
      Real.rpow_sub hr, Real.rpow_two, Real.rpow_natCast]
    ring
  rw [← mul_assoc, hc]

/-- Regularized energy is invariant under matching positive space/radius scaling. -/
theorem regularizedDirichletEnergy_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b a : E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    regularizedDirichletEnergy (fun j => (hu j).compAddSmul b hr.ne') a s =
      regularizedDirichletEnergy hu (b + r • a) (r * s) :=
  weightedDirichletEnergy_compAddSmul hu _ b a hr hs
/-- Classical energy is invariant under matching positive space/radius scaling. -/
theorem scaledDirichletEnergy_compAddSmul
    (hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω)
    (b a : E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    scaledDirichletEnergy (fun j => (hu j).compAddSmul b hr.ne') a s =
      scaledDirichletEnergy hu (b + r • a) (r * s) := by
  unfold scaledDirichletEnergy
  simp_rw [weakEnergyDensity_compAddSmul]
  rw [integral_const_mul, ← Metric.preimage_add_smul_ball b a hr s,
    integral_comp_add_smul volume (weakEnergyDensity hu) b hr.ne',
    finrank_euclideanSpace_fin, smul_eq_mul]
  have hc : s ^ (2 - (d : ℝ)) * (r ^ 2 * |(r ^ d)⁻¹|) = (r * s) ^ (2 - (d : ℝ)) := by
    rw [abs_of_pos (inv_pos.mpr (pow_pos hr d)), Real.mul_rpow hr.le hs.le,
      Real.rpow_sub hr, Real.rpow_two, Real.rpow_natCast]
    ring
  rw [← hc]
  ring

/-- Regularized energy on an open restriction of a rescaled source equals the
original energy on the corresponding retained query ball. -/
theorem regularizedDirichletEnergy_restrict_compAddSmul
    (hΩ : MeasurableSet Ω)
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (b : E) {r : ℝ} (hr : 0 < r)
    {U : Set E} (hU : IsOpen U)
    (hUΩ : U ⊆ (fun y => b + r • y) ⁻¹' Ω)
    (a : E) {s : ℝ} (hs : 0 < s) (hball : ball a s ⊆ U) :
    regularizedDirichletEnergy (fun j =>
      ((hu j).compAddSmul b hr.ne').restrict hU hUΩ) a s =
      regularizedDirichletEnergy hu (b + r • a) (r * s) := by
  rw [regularizedDirichletEnergy_restrict
    (hΩ.preimage (by fun_prop)) hU hUΩ _ a hs hball]
  exact regularizedDirichletEnergy_compAddSmul hu b a hr hs

/-- Supremal regularized energy over a center ball is unchanged by matching
rescaling and source restriction, provided every query ball is retained. This
identifies the sets of energy values and requires no attainment assumption. -/
theorem sSup_regularizedDirichletEnergy_restrict_compAddSmul
    (hΩ : MeasurableSet Ω)
    (hu : ∀ j, MemW1pWitness 2 (fun y => u y j) Ω)
    (b : E) {r : ℝ} (hr : 0 < r)
    {U : Set E} (hU : IsOpen U)
    (hUΩ : U ⊆ (fun y => b + r • y) ⁻¹' Ω)
    (a : E) (ρ : ℝ) {t : ℝ} (ht : 0 < t)
    (hqueries : ∀ y ∈ ball a ρ, ball y t ⊆ U) :
    sSup ((fun y => regularizedDirichletEnergy (fun j =>
      ((hu j).compAddSmul b hr.ne').restrict hU hUΩ) y t) '' ball a ρ) =
      sSup ((fun y => regularizedDirichletEnergy hu y (r * t)) ''
        ball (b + r • a) (r * ρ)) := by
  congr 1
  ext e
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨b + r • y, ?_, ?_⟩
    · have hp := Metric.preimage_add_smul_ball b a hr ρ
      rw [← hp] at hy
      exact hy
    · exact (regularizedDirichletEnergy_restrict_compAddSmul
        hΩ hu b hr hU hUΩ y ht (hqueries y hy)).symm
  · rintro ⟨y, hy, rfl⟩
    let z := r⁻¹ • (y - b)
    have hzid : b + r • z = y := by
      simp only [z, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    have hz : z ∈ ball a ρ := by
      rw [← Metric.preimage_add_smul_ball b a hr ρ]
      change b + r • z ∈ ball (b + r • a) (r * ρ)
      rwa [hzid]
    refine ⟨z, hz, ?_⟩
    simpa only [hzid] using regularizedDirichletEnergy_restrict_compAddSmul
      hΩ hu b hr hU hUΩ z ht (hqueries z hz)

/-- Translation invariance of an actual Sobolev map transfers to its weak energy
on compactly supported tests whose original and translated supports are retained.
The weak-gradient identity follows from uniqueness, without limit stationarity. -/
theorem integral_energy_translate_of_ae_invariant
    {u : E → EuclideanSpace ℝ (Fin n)} (hΩ : IsOpen Ω)
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω) (a : E)
    (hinv : (fun x => u (a + x)) =ᵐ[volume] u)
    {φ : E → ℝ} (hφs : tsupport φ ⊆ Ω)
    (hφa : tsupport φ ⊆ (fun x => a + x) ⁻¹' Ω) :
    (∫ x in Ω, weakEnergyDensity hu x * φ (x - a)) =
      ∫ x in Ω, weakEnergyDensity hu x * φ x := by
  let U := Ω ∩ (fun x => a + x) ⁻¹' Ω
  have hp : IsOpen ((fun x => a + x) ⁻¹' Ω) := hΩ.preimage (by fun_prop)
  have hU : IsOpen U := hΩ.inter hp
  have hs : tsupport φ ⊆ U := fun x hx => ⟨hφs hx, hφa hx⟩
  let hv := fun j => (hu j).restrict hU inter_subset_left
  let hw := fun j => ((hu j).compAddSmul a (by norm_num : (1 : ℝ) ≠ 0)).restrict
    hU (by simpa only [one_smul] using (inter_subset_right : U ⊆ (fun x => a + x) ⁻¹' Ω))
  have heq := weakEnergyDensity_ae_eq hU hw hv (by
    simpa only [one_smul] using hinv.filter_mono (ae_mono Measure.restrict_le_self))
  have heq' : (fun x => weakEnergyDensity hu (a + x)) =ᵐ[volume.restrict U]
      weakEnergyDensity hu := by
    filter_upwards [heq] with x hx
    simpa only [hw, hv, weakEnergyDensity_restrict, weakEnergyDensity_compAddSmul,
      one_smul, one_pow, one_mul] using hx
  have hchange := integral_comp_add_smul volume
    (fun x => weakEnergyDensity hu x * φ (x - a)) a
    (by norm_num : (1 : ℝ) ≠ 0) Ω
  simp only [one_smul, one_pow, inv_one, abs_one, add_sub_cancel_left] at hchange
  have hleft : (∫ x in (fun x => a + x) ⁻¹' Ω,
      weakEnergyDensity hu (a + x) * φ x) =
      ∫ x in U, weakEnergyDensity hu (a + x) * φ x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hp.measurableSet inter_subset_right
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx.2 (hs hh)), mul_zero]
  have hright : (∫ x in Ω, weakEnergyDensity hu x * φ x) =
      ∫ x in U, weakEnergyDensity hu x * φ x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet inter_subset_left
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hh => hx.2 (hs hh)), mul_zero]
  rw [← hchange, hleft, hright]
  apply integral_congr_ae
  filter_upwards [heq'] with x hx
  rw [hx]


end DeGiorgi
