/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Topology.MetricSpace.SeparatedCover
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Open-neighborhood volume from packing at the same cutoff

A finite maximal separated net is taken inside the actual totally bounded set.
The testing radius is C*r and the cutoff weight remains r^k. The literal open
r-thickening is covered by balls of radius (2*C+1)*r. No measurability of the
set, positive dimension, nonempty-set assumption or finite packing coefficient
is needed. Haar normalization is retained through the actual unit-ball mass.
-/

section

open Set Metric MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace MeasureTheory.Measure

/-- Finite centered packing at one positive cutoff bounds the actual open
thickening in a finite-dimensional normed space. The power of the cutoff is
`finrank - k`; the rank bound is explicit, including rank and dimension zero. -/
theorem thickening_le_of_finite_inflated_ball_packing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ]
    (k : ℕ) (hk : k ≤ Module.finrank ℝ E) (S : Set E) (hS : TotallyBounded S)
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (P : ℝ≥0∞)
    (hpack : ∀ J : Finset E, (∀ x ∈ J, x ∈ S) →
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y →
        Disjoint (ball x (C * r)) (ball y (C * r))) →
      ∑ _x ∈ J, ENNReal.ofReal r ^ k ≤ P) :
    μ (thickening r S) ≤ μ (ball (0 : E) 1) *
      ENNReal.ofReal (2 * C + 1) ^ Module.finrank ℝ E * P *
        ENNReal.ofReal r ^ (Module.finrank ℝ E - k) := by
  classical
  let η : ℝ≥0 := ⟨2 * C * r, by positivity⟩
  have hη : 0 < η := by change (0 : ℝ) < 2 * C * r; positivity
  obtain ⟨A, hAS, hA, hsep, hcover⟩ :=
    exists_finite_separated_cover_of_totallyBounded (ε := η) hη hS
  let J : Finset E := hA.toFinset
  have hJ : ∀ x ∈ J, x ∈ S := fun x hx => hAS (hA.mem_toFinset.mp hx)
  have hdisjoint : ∀ x ∈ J, ∀ y ∈ J, x ≠ y →
      Disjoint (ball x (C * r)) (ball y (C * r)) := by
    intro x hx y hy hxy
    have hs := hsep (hA.mem_toFinset.mp hx) (hA.mem_toFinset.mp hy) hxy
    change (η : ℝ≥0∞) < edist x y at hs
    rw [edist_nndist] at hs
    have hd : 2 * C * r < dist x y :=
      NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hs)
    apply ball_disjoint_ball
    linarith only [hd]
  have hcost : (J.card : ℝ≥0∞) * ENNReal.ofReal r ^ k ≤ P := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using hpack J hJ hdisjoint
  have hballs : thickening r S ⊆ ⋃ x ∈ J, ball x ((2 * C + 1) * r) := by
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp hz
    obtain ⟨x, hx, hyx⟩ := hcover hy
    have hd : dist y x ≤ 2 * C * r := by
      change edist y x ≤ (η : ℝ≥0∞) at hyx
      rw [edist_nndist] at hyx
      exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hyx)
    refine mem_iUnion₂.mpr ⟨x, hA.mem_toFinset.mpr hx, ?_⟩
    change dist z x < (2 * C + 1) * r
    have htri := dist_triangle z y x
    nlinarith only [hzy, hd, htri]
  have hcoeff : 0 < 2 * C + 1 := by linarith only [hC]
  have houter : 0 < (2 * C + 1) * r := mul_pos hcoeff hr
  have hpower : ENNReal.ofReal r ^ Module.finrank ℝ E =
      ENNReal.ofReal r ^ (Module.finrank ℝ E - k) * ENNReal.ofReal r ^ k := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    exact pow_add _ _ _
  calc
    μ (thickening r S) ≤ μ (⋃ x ∈ J, ball x ((2 * C + 1) * r)) := measure_mono hballs
    _ ≤ ∑ x ∈ J, μ (ball x ((2 * C + 1) * r)) := measure_biUnion_finset_le _ _
    _ = (J.card : ℝ≥0∞) *
        (ENNReal.ofReal (((2 * C + 1) * r) ^ Module.finrank ℝ E) * μ (ball 0 1)) := by
      simp only [μ.addHaar_ball_of_pos _ houter, Finset.sum_const, nsmul_eq_mul]
    _ = (μ (ball (0 : E) 1) * ENNReal.ofReal (2 * C + 1) ^ Module.finrank ℝ E *
          ENNReal.ofReal r ^ (Module.finrank ℝ E - k)) *
            ((J.card : ℝ≥0∞) * ENNReal.ofReal r ^ k) := by
      rw [ENNReal.ofReal_pow houter.le, ENNReal.ofReal_mul hcoeff.le, mul_pow, hpower]
      ring
    _ ≤ (μ (ball (0 : E) 1) * ENNReal.ofReal (2 * C + 1) ^ Module.finrank ℝ E *
          ENNReal.ofReal r ^ (Module.finrank ℝ E - k)) * P := mul_le_mul' le_rfl hcost
    _ = _ := by ring

end MeasureTheory.Measure
end

end
