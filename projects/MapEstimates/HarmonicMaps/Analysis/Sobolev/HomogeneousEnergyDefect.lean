/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.RadialEnergyHomogeneity
import Mathlib.Topology.ContinuousMap.CompactlySupported

import HarmonicMaps.Analysis.Sobolev.EnergyScaling


/-!
# Symmetries of the specified Sobolev energy defect

A homogeneous total measure decomposed into the local Sobolev energy of a radial
map and a defect has a homogeneous defect. Weak-gradient uniqueness supplies the
map-energy scaling; no stationarity of the limiting map is assumed.
Translation invariance of the actual map and total energy likewise passes to
the same defect, using the same local compact-test decomposition.
-/
open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported
noncomputable section
namespace DeGiorgi
variable {d n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

/-- Subtracting the energy of a radial locally Sobolev map from a homogeneous total
energy measure preserves homogeneity, with all tests interpreted locally. -/
theorem integral_comp_smul_energy_defect_of_radial_map
    {v : E → T} (hv : ∀ j : ℕ, ∀ a, MemW1pWitness 2 (fun x => v x a)
      (Metric.ball 0 ((j : ℝ) + 1)))
    (hinv : ∀ t : ℝ, 0 < t → (fun x => v (t • x)) =ᵐ[volume] v)
    {μ ν : Measure E}
    (hμ : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ → ∀ t : ℝ, 0 < t →
      (∫ x, φ (t • x) ∂μ) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂μ)
    (hdecomp : ∀ j : ℕ, ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
      (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 ((j : ℝ) + 1), weakEnergyDensity (hv j) x * φ x) +
        ∫ x, φ x ∂ν)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    {t : ℝ} (ht : 0 < t) :
    (∫ x, φ (t • x) ∂ν) = t ^ (2 - (d : ℝ)) * ∫ x, φ x ∂ν := by
  have hcontract {ψ : E → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ)
      {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
      (∫ x, ψ (r • x) ∂ν) = r ^ (2 - (d : ℝ)) * ∫ x, ψ x ∂ν := by
    obtain ⟨C, hC⟩ := hs.isBounded.exists_norm_le
    obtain ⟨j, hj⟩ := exists_nat_gt (C / r)
    let R : ℝ := (j : ℝ) + 1
    have hR : 0 < R := by dsimp only [R]; positivity
    have hCr : C < r * R := by
      have hh : C / r < R := hj.trans (lt_add_one _)
      exact (div_lt_iff₀ hr).mp hh |>.trans_eq (mul_comm _ _)
    have hψs : tsupport ψ ⊆ Metric.ball (0 : E) (r * R) := by
      intro x hx
      simpa only [Metric.mem_ball, dist_zero_right] using (hC x hx).trans_lt hCr
    have hrR : r * R ≤ R := mul_le_of_le_one_left hR.le hr1
    have hψR : tsupport ψ ⊆ Metric.ball (0 : E) R :=
      hψs.trans (Metric.ball_subset_ball hrR)
    have hscaled : tsupport (fun x => ψ (r • x)) ⊆ Metric.ball (0 : E) R := by
      intro x hx
      have hh := hψs (tsupport_comp_subset_preimage ψ (by fun_prop :
        Continuous (fun x : E => r • x)) hx)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le] at hh
      simpa only [Metric.mem_ball, dist_zero_right] using (mul_lt_mul_iff_right₀ hr).mp hh
    let ψc : C_c(E, ℝ) := ⟨⟨ψ, hc⟩, hs⟩
    let ψr : C_c(E, ℝ) := ⟨⟨fun x => ψ (r • x), hc.comp (by fun_prop)⟩,
      hs.comp_homeomorph (Homeomorph.smulOfNeZero r hr.ne')⟩
    have hfirst := hdecomp j ψc hψR
    have hsecond := hdecomp j ψr hscaled
    have he := integral_weakEnergyDensity_mul_comp_smul_of_ae_invariant hR (hv j) hr hr1
      ((hinv r hr).filter_mono (ae_mono Measure.restrict_le_self)) hψs
    have hm := hμ ψ hc hs r hr
    change (∫ x, ψ x ∂μ) = (∫ x in Metric.ball 0 R, weakEnergyDensity (hv j) x * ψ x) +
      ∫ x, ψ x ∂ν at hfirst
    change (∫ x, ψ (r • x) ∂μ) =
      (∫ x in Metric.ball 0 R, weakEnergyDensity (hv j) x * ψ (r • x)) +
        ∫ x, ψ (r • x) ∂ν at hsecond
    calc
      _ = (∫ x, ψ (r • x) ∂μ) -
          ∫ x in Metric.ball 0 R, weakEnergyDensity (hv j) x * ψ (r • x) := by linarith
      _ = r ^ (2 - (d : ℝ)) * ((∫ x, ψ x ∂μ) -
          ∫ x in Metric.ball 0 R, weakEnergyDensity (hv j) x * ψ x) := by rw [hm, he]; ring
      _ = _ := by rw [hfirst]; ring
  by_cases ht1 : t ≤ 1
  · exact hcontract hφ hφc ht ht1
  have hc := hcontract (hφ.comp (by fun_prop : Continuous (fun x : E => t • x)))
    (hφc.comp_homeomorph (Homeomorph.smulOfNeZero t ht.ne'))
    (inv_pos.mpr ht) ((inv_le_one₀ ht).mpr (le_of_not_ge ht1))
  change (∫ x, φ (t • (t⁻¹ • x)) ∂ν) =
    t⁻¹ ^ (2 - (d : ℝ)) * ∫ x, φ (t • x) ∂ν at hc
  simp only [smul_inv_smul₀ ht.ne'] at hc
  have hp : t ^ (2 - (d : ℝ)) * t⁻¹ ^ (2 - (d : ℝ)) = 1 := by
    rw [← Real.mul_rpow ht.le (inv_nonneg.mpr ht.le), mul_inv_cancel₀ ht.ne', Real.one_rpow]
  calc
    _ = t ^ (2 - (d : ℝ)) * (t⁻¹ ^ (2 - (d : ℝ)) * ∫ x, φ (t • x) ∂ν) := by
      rw [← mul_assoc, hp, one_mul]
    _ = _ := by rw [← hc]
/-- A translation symmetry of both entries of a local Sobolev/defect pair is a
translation symmetry of their total energy. The actual local energy decomposition
is retained, so the defect term is never dropped. -/
theorem integral_totalEnergy_translate_of_pair_invariant
    {v : E → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j : ℕ, ∀ a, MemW1pWitness 2 (fun x => v x a)
      (Metric.ball 0 ((j : ℝ) + 1))) (a : E)
    (hinv : (fun x => v (a + x)) =ᵐ[volume] v)
    {μ ν : Measure E}
    (hν : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ →
      (∫ x, φ (x - a) ∂ν) = ∫ x, φ x ∂ν)
    (hdecomp : ∀ j : ℕ, ∀ φ : C_c(E, ℝ), tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
      (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 ((j : ℝ) + 1), weakEnergyDensity (hv j) x * φ x) +
        ∫ x, φ x ∂ν)
    {φ : E → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∫ x, φ (x - a) ∂μ) = ∫ x, φ x ∂μ := by
  obtain ⟨C, hC⟩ := hφc.isBounded.exists_norm_le
  obtain ⟨j, hj⟩ := exists_nat_gt (C + ‖a‖)
  let R : ℝ := (j : ℝ) + 1
  have hCR : C + ‖a‖ < R := hj.trans (lt_add_one _)
  have hφR : tsupport φ ⊆ Metric.ball (0 : E) R := by
    intro x hx
    have hh := hC x hx
    simp only [Metric.mem_ball, dist_zero_right]
    linarith only [hh, hCR, norm_nonneg a]
  have hφaR : tsupport φ ⊆ (fun x => a + x) ⁻¹' Metric.ball (0 : E) R := by
    intro x hx
    change dist (a + x) 0 < R
    rw [dist_zero_right]
    exact (norm_add_le a x).trans_lt (by linarith only [hC x hx, hCR])
  have htranslated : tsupport (fun x => φ (x - a)) ⊆ Metric.ball (0 : E) R := by
    intro x hx
    have hh := hφaR (tsupport_comp_subset_preimage φ
      (by fun_prop : Continuous (fun x : E => x - a)) hx)
    simpa only [mem_preimage, add_sub_cancel] using hh
  have hc : Continuous (fun x => φ (x - a)) := hφ.comp (by fun_prop)
  have hk : HasCompactSupport (fun x => φ (x - a)) :=
    hφc.comp_homeomorph (Homeomorph.addRight (-a))
  let φc : C_c(E, ℝ) := ⟨⟨φ, hφ⟩, hφc⟩
  let φa : C_c(E, ℝ) := ⟨⟨fun x => φ (x - a), hc⟩, hk⟩
  have hfirst := hdecomp j φc hφR
  have hsecond := hdecomp j φa htranslated
  change (∫ x, φ x ∂μ) = (∫ x in Metric.ball 0 R, weakEnergyDensity (hv j) x * φ x) +
    ∫ x, φ x ∂ν at hfirst
  change (∫ x, φ (x - a) ∂μ) =
    (∫ x in Metric.ball 0 R, weakEnergyDensity (hv j) x * φ (x - a)) +
      ∫ x, φ (x - a) ∂ν at hsecond
  rw [hsecond, integral_energy_translate_of_ae_invariant Metric.isOpen_ball (hv j) a
    hinv hφR hφaR, hν φ hφ hφc, ← hfirst]


end DeGiorgi

open MeasureTheory Filter Set
open scoped ENNReal Topology CompactlySupported

noncomputable section
namespace DeGiorgi

/-- Translation invariance of a locally Sobolev map and its specified total
energy measure passes to the same defect in the actual local test decomposition.
No stationarity or strong convergence of the limiting map is needed. -/
theorem integral_energyDefect_translate_of_totalEnergy_invariant
    {d n : ℕ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j : ℕ, ∀ b, MemW1pWitness 2 (fun x => v x b)
      (Metric.ball 0 ((j : ℝ) + 1))) (a : EuclideanSpace ℝ (Fin d))
    (hinv : (fun x => v (a + x)) =ᵐ[volume] v)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous φ → HasCompactSupport φ →
      (∫ x, φ (x - a) ∂μ) = ∫ x, φ x ∂μ)
    (hdecomp : ∀ j : ℕ, ∀ φ : C_c(EuclideanSpace ℝ (Fin d), ℝ),
      tsupport φ ⊆ Metric.ball 0 ((j : ℝ) + 1) →
      (∫ x, φ x ∂μ) =
        (∫ x in Metric.ball 0 ((j : ℝ) + 1), weakEnergyDensity (hv j) x * φ x) +
          ∫ x, φ x ∂ν)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    (∫ x, φ (x - a) ∂ν) = ∫ x, φ x ∂ν := by
  obtain ⟨C, hC⟩ := hφc.isBounded.exists_norm_le
  obtain ⟨j, hj⟩ := exists_nat_gt (C + ‖a‖)
  let R : ℝ := (j : ℝ) + 1
  have hCR : C + ‖a‖ < R := hj.trans (lt_add_one _)
  have hφR : tsupport φ ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro x hx
    have hh := hC x hx
    simp only [Metric.mem_ball, dist_zero_right]
    linarith only [hh, hCR, norm_nonneg a]
  have hφaR : tsupport φ ⊆
      (fun x => a + x) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro x hx
    change dist (a + x) 0 < R
    rw [dist_zero_right]
    exact (norm_add_le a x).trans_lt (by linarith only [hC x hx, hCR])
  have htranslated : tsupport (fun x => φ (x - a)) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro x hx
    have hh := hφaR (tsupport_comp_subset_preimage φ
      (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin d) => x - a)) hx)
    simpa only [mem_preimage, add_sub_cancel] using hh
  have hc : Continuous (fun x => φ (x - a)) := hφ.comp (by fun_prop)
  have hk : HasCompactSupport (fun x => φ (x - a)) :=
    hφc.comp_homeomorph (Homeomorph.addRight (-a))
  let φc : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨⟨φ, hφ⟩, hφc⟩
  let φa : C_c(EuclideanSpace ℝ (Fin d), ℝ) := ⟨⟨fun x => φ (x - a), hc⟩, hk⟩
  have hfirst := hdecomp j φc hφR
  have hsecond := hdecomp j φa htranslated
  change (∫ x, φ x ∂μ) =
    (∫ x in Metric.ball 0 R, weakEnergyDensity (hv j) x * φ x) +
      ∫ x, φ x ∂ν at hfirst
  change (∫ x, φ (x - a) ∂μ) =
    (∫ x in Metric.ball 0 R, weakEnergyDensity (hv j) x * φ (x - a)) +
      ∫ x, φ (x - a) ∂ν at hsecond
  rw [integral_energy_translate_of_ae_invariant Metric.isOpen_ball (hv j) a
    hinv hφR hφaR, hμ φ hφ hφc, hfirst] at hsecond
  exact add_left_cancel hsecond.symm

end DeGiorgi
