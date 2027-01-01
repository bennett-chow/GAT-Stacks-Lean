/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Topology.MetricSpace.SeparatedCover
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! Hausdorff measure at a real exponent from scale-uniform finite packings. -/
noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology MeasureTheory

namespace MeasureTheory

/-- A packing bound for the separated subsets of a compact set gives a finite
Hausdorff measure at the same (possibly nonintegral) exponent. -/
theorem hausdorffMeasure_le_of_compact_packing {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {K : Set X} (hK : IsCompact K) {d D : ℝ} (hd : 0 ≤ d)
    (hpack : ∀ r : ℝ≥0, 0 < r → r ≤ 1 → ∀ F : Finset X, ↑F ⊆ K →
      (Pairwise fun i j : F => 4 * (r : ℝ) ≤ dist (i : X) (j : X)) →
      (F.card : ℝ) * (r : ℝ) ^ d ≤ D) :
    μH[d] K ≤ ENNReal.ofReal (D * 8 ^ d) := by
  classical
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr (k) : 0 < r k := by dsimp [r]; positivity
  have hr₁ (k) : r k ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  let ρ (k : ℕ) : ℝ≥0 := ⟨4 * r k, by positivity⟩
  have hρ (k) : ρ k ≠ 0 := (show 0 < ρ k from mul_pos (by norm_num) (hr k)).ne'
  choose F hsub hsep hcov using fun k => hK.exists_finset_isSeparated_isCover (hρ k)
  let t (k : ℕ) (i : F k) : Set X := closedBall (i : X) (ρ k)
  have hdiam (k : ℕ) (i : F k) : ediam (t k i) ≤ ENNReal.ofReal (8 * r k) := by
    apply ediam_le_of_forall_dist_le
    intro a ha b hb
    have ha' : dist a (i : X) ≤ 4 * r k := ha
    have hb' : dist b (i : X) ≤ 4 * r k := hb
    linarith only [ha', hb', dist_triangle_right a b (i : X)]
  have hcov' (k : ℕ) : K ⊆ ⋃ i : F k, t k i := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcov k hx
    refine mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    change edist x y ≤ (ρ k : ℝ≥0∞) at hxy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hxy
    exact (ENNReal.ofReal_le_ofReal_iff (ρ k).property).mp hxy
  have hsum (k : ℕ) : (∑ i : F k, ediam (t k i) ^ d) ≤ ENNReal.ofReal (D * 8 ^ d) := by
    have hc := hpack ⟨r k, (hr k).le⟩ (hr k) (hr₁ k) (F k) (hsub k) (by
      intro i j hij
      have H := hsep k i.property j.property (fun e => hij (Subtype.ext e))
      change (ρ k : ℝ≥0∞) < edist (i : X) (j : X) at H
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at H
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (ρ k).property).mp H).le)
    calc
      _ ≤ ∑ _i : F k, ENNReal.ofReal ((8 * r k) ^ d) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hd]
        exact ENNReal.rpow_le_rpow (hdiam k i) hd
      _ = ENNReal.ofReal (((F k).card : ℝ) * ((8 * r k) ^ d)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        rw [Real.mul_rpow (by norm_num) (hr k).le]
        calc
          _ = (((F k).card : ℝ) * (r k) ^ d) * 8 ^ d := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity))
  have hz : Tendsto (fun k => ENNReal.ofReal (8 * r k)) atTop (𝓝 0) := by
    simpa [r, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (8 : ℝ)) atTop (𝓝 8)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat)
  exact (hausdorffMeasure_le_liminf_sum d K _ hz t
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov')).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hsum).frequently)

end MeasureTheory
