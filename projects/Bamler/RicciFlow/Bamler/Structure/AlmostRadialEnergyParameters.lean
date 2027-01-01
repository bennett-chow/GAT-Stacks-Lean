/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostRadialWeightedPairings

/-! # Numerical parameters for the radial energy defect

These exact coefficients select the common tolerance in Bamler III
`eq_nabq2_4q_small_proof`. Actual geometric estimates and their application
are separate dependencies. No dimension positivity or entropy sign is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.Bamler.Structure

/-- Auxiliary tolerance for the two weighted pairing contributions. -/
def almostRadialEnergyAuxTolerance (n : ℕ) (ε : ℝ) : ℝ :=
  ε / (8 * ((n : ℝ) + 1) * (Real.sqrt (Real.pi / ε) + 1))

/-- The auxiliary tolerance is positive, subordinate to epsilon and absorbs
the exact summed pairing coefficient, including dimension zero. -/
theorem almostRadialEnergyAuxTolerance_spec (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialEnergyAuxTolerance n ε ∧
      almostRadialEnergyAuxTolerance n ε ≤ ε ∧
      (4 * Real.sqrt (Real.pi / ε) + 2) * (n : ℝ) *
        almostRadialEnergyAuxTolerance n ε ≤ ε / 2 := by
  let s := Real.sqrt (Real.pi / ε)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hd : 0 < 8 * ((n : ℝ) + 1) * (s + 1) := by positivity
  have hd1 : 1 ≤ 8 * ((n : ℝ) + 1) * (s + 1) := by
    nlinarith only [hn, hs, mul_nonneg hn hs]
  have hcoef : (4 * s + 2) * (n : ℝ) ≤
      (8 * ((n : ℝ) + 1) * (s + 1)) / 2 := by
    nlinarith only [hn, hs]
  change 0 < ε / (8 * ((n : ℝ) + 1) * (s + 1)) ∧ _
  refine ⟨div_pos hε hd, ?_, ?_⟩
  · change ε / (8 * ((n : ℝ) + 1) * (s + 1)) ≤ ε
    apply (div_le_iff₀ hd).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hd1 hε.le
  · change (4 * s + 2) * (n : ℝ) *
        (ε / (8 * ((n : ℝ) + 1) * (s + 1))) ≤ ε / 2
    calc
      _ ≤ (8 * ((n : ℝ) + 1) * (s + 1)) / 2 *
          (ε / (8 * ((n : ℝ) + 1) * (s + 1))) :=
        mul_le_mul_of_nonneg_right hcoef (div_nonneg hε.le hd.le)
      _ = ε / 2 := by field_simp

/-- Exact radius-normalized numerical energy error before the geometric assembly. -/
def almostRadialEnergyError (n : ℕ) (Y ε δ : ℝ) : ℝ :=
  let C := (32 * ((n : ℝ) / 2 + 1) + 192 * (n : ℝ) ^ 2) / ε ^ 2
  let D := almostRadialHessianError n ε δ
  Real.sqrt (Real.pi / ε) * (2 * Real.sqrt D * Real.sqrt C) +
    4 / ε * Real.sqrt ((n : ℝ) / ε) * Real.sqrt D + 8 * (n : ℝ) * δ / ε +
    δ * (32 * (1 + Y / ε) / ε ^ 2 + 16 * (n : ℝ) / ε)

/-- The error tends to zero for every real entropy and band parameter,
including epsilon zero under the standard total real operations. -/
theorem tendsto_almostRadialEnergyError_zero (n : ℕ) (Y ε : ℝ) :
    Tendsto (almostRadialEnergyError n Y ε) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (almostRadialEnergyError n Y ε) := by
    unfold almostRadialEnergyError almostRadialHessianError
    fun_prop
  simpa only [almostRadialEnergyError, almostRadialHessianError,
    mul_zero, zero_div, Real.sqrt_zero, zero_mul, add_zero] using hc.tendsto (0 : ℝ)

private theorem exists_radial_energy_threshold (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0,
      δ₀ ≤ min
        (min (weakSplittingDimensionThreshold n) ((min ε (16 : ℝ)⁻¹) ^ 2 / 32))
        (almostRadialWeightedPairingThreshold n (almostRadialEnergyAuxTolerance n ε)) ∧
      ∀ δ ∈ Ioc (0 : ℝ) δ₀, almostRadialEnergyError n Y ε δ ≤ ε / 2 := by
  let cap := min
    (min (weakSplittingDimensionThreshold n) ((min ε (16 : ℝ)⁻¹) ^ 2 / 32))
    (almostRadialWeightedPairingThreshold n (almostRadialEnergyAuxTolerance n ε))
  have hcap : 0 < cap := lt_min
    (lt_min (weakSplittingDimensionThreshold_spec n).1 (by positivity))
    (almostRadialWeightedPairingThreshold_pos n (almostRadialEnergyAuxTolerance_spec n hε).1)
  have ht : ∀ᶠ δ in 𝓝 (0 : ℝ), almostRadialEnergyError n Y ε δ < ε / 2 :=
    (tendsto_almostRadialEnergyError_zero n Y ε).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨ρ, hρ, hbound⟩ := Metric.eventually_nhds_iff.mp ht
  refine ⟨min cap (ρ / 2), lt_min hcap (half_pos hρ), min_le_left _ _, ?_⟩
  intro δ hδ
  apply (hbound ?_).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ.1.le]
  exact (hδ.2.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)

/-- A positive dimension/entropy/band-only threshold for positive epsilon,
and zero for nonpositive epsilon. -/
def almostRadialEnergyThreshold (n : ℕ) (Y ε : ℝ) : ℝ :=
  if h : 0 < ε then Classical.choose (exists_radial_energy_threshold n Y h) else 0

/-- The threshold simultaneously enforces dimension, moment and weighted-pairing
caps and the half-epsilon error bound, with a closed upper delta endpoint. -/
theorem almostRadialEnergyThreshold_spec (n : ℕ) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < almostRadialEnergyThreshold n Y ε ∧
      almostRadialEnergyThreshold n Y ε ≤ weakSplittingDimensionThreshold n ∧
      almostRadialEnergyThreshold n Y ε ≤ (min ε (16 : ℝ)⁻¹) ^ 2 / 32 ∧
      almostRadialEnergyThreshold n Y ε ≤
        almostRadialWeightedPairingThreshold n (almostRadialEnergyAuxTolerance n ε) ∧
      ∀ δ ∈ Ioc (0 : ℝ) (almostRadialEnergyThreshold n Y ε),
        almostRadialEnergyError n Y ε δ ≤ ε / 2 := by
  have hh := Classical.choose_spec (exists_radial_energy_threshold n Y hε)
  simp only [almostRadialEnergyThreshold, dite_eq_left hε]
  have hc := hh.2.1.trans (min_le_left _ _)
  exact ⟨hh.1, hc.trans (min_le_left _ _), hc.trans (min_le_right _ _),
    hh.2.1.trans (min_le_right _ _), hh.2.2⟩

end RicciFlow.Bamler.Structure
