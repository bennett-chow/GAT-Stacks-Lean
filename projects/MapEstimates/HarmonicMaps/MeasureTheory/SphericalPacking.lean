/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.SphericalHausdorff
import HarmonicMaps.Topology.MetricSpace.SeparatedCover

/-!
# Literal spherical measure from finite centered packing

The proof uses positive-scale separated finite covers of the same
set and literal spherical covering contents. Neither measurability of the set
nor finite measure is assumed. No semicontinuity of Hausdorff measure is used.
-/

section

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace MeasureTheory.Measure

/-- A uniform finite centered-ball packing bound on a totally bounded set
bounds its actual spherical covering measure. The factor four is the ratio
between covering radius 2η and disjoint testing radius η/2. -/
theorem sphericalHausdorffMeasure_le_of_finite_centered_packing
    {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (S : Set E) (hS : TotallyBounded S) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (C : ℝ≥0∞)
    (hpack : ∀ J : Finset E, (∀ x ∈ J, x ∈ S) →
      ∀ t : ℝ, 0 < t → t ≤ r₀ →
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → Disjoint (ball x t) (ball y t)) →
      ∑ _x ∈ J, ENNReal.ofReal t ^ k ≤ C) :
    (sphericalHausdorffMeasure k : Measure E) S ≤ (4 : ℝ≥0∞) ^ k * C := by
  classical
  rw [sphericalHausdorffMeasure_apply]
  refine iSup_le fun h => iSup_le fun hh => ?_
  let η : ℝ := min r₀ (h / 2)
  have hη : 0 < η := lt_min hr₀ (by positivity)
  have hηr : η ≤ r₀ := min_le_left _ _
  have hηh : 2 * η ≤ h := by have hs := min_le_right r₀ (h / 2); linarith
  let ε : ℝ≥0 := ⟨η, hη.le⟩
  obtain ⟨A, hAsub, hA, hAsep, hcover⟩ :=
    exists_finite_separated_cover_of_totallyBounded
      (ε := ε) (show 0 < ε from hη) hS
  let J : Finset E := hA.toFinset
  have hJ : ∀ x ∈ J, x ∈ S := fun x hx => hAsub (hA.mem_toFinset.mp hx)
  have hdisjoint : ∀ x ∈ J, ∀ y ∈ J, x ≠ y →
      Disjoint (ball x (η / 2)) (ball y (η / 2)) := by
    intro x hx y hy hxy
    have hs := hAsep (hA.mem_toFinset.mp hx) (hA.mem_toFinset.mp hy) hxy
    change (ε : ℝ≥0∞) < edist x y at hs
    rw [edist_nndist] at hs
    have hd : η < dist x y := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hs)
    apply ball_disjoint_ball
    linarith only [hd]
  have hcost := hpack J hJ (η / 2) (by positivity)
    (by linarith only [hηr, hη]) hdisjoint
  have hballs : S ⊆ ⋃ x : J, ball (x : E) (2 * η) := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := hcover hz
    have hd : dist z x ≤ η := by
      change edist z x ≤ (ε : ℝ≥0∞) at hzx
      rw [edist_nndist] at hzx
      exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hzx)
    refine mem_iUnion.mpr ⟨⟨x, hA.mem_toFinset.mpr hx⟩, ?_⟩
    change dist z x < 2 * η
    linarith only [hd, hη]
  have hscale : ENNReal.ofReal (2 * η) = (4 : ℝ≥0∞) * ENNReal.ofReal (η / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    congr 1
    ring
  calc
    sphericalHausdorffContent k h S ≤ ∑' _x : J, ENNReal.ofReal (2 * η) ^ k :=
      sphericalHausdorffContent_le_tsum_of_ball_cover k h S
        (fun x : J => (x : E)) (fun _ => 2 * η)
        (fun _ => by positivity) (fun _ => hηh) hballs
    _ = (4 : ℝ≥0∞) ^ k * ∑ x ∈ J, ENNReal.ofReal (η / 2) ^ k := by
      rw [tsum_fintype]
      simp [hscale, mul_pow, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_assoc]
    _ ≤ (4 : ℝ≥0∞) ^ k * C := mul_le_mul' le_rfl hcost

end MeasureTheory.Measure
end

end
