/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.LogarithmicMeasure

/-!
# Lower-integral comparison on separated geometric shells

Each positive shell has logarithmic mass for the measure `dr/r`. Geometric
separation makes the shells disjoint, so shellwise lower bounds control a
finite sum by the lower Lebesgue integral. No measurability or finiteness of
the upper integrand is assumed.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace MeasureTheory

/-- A shellwise lower bound controls a discrete geometric sum by the lower
Lebesgue integral against `dr/r`. The shell separation, and hence disjointness,
is derived from `b * q < a`. The weights and the upper integrand can take the
value infinity and need not be measurable. -/
theorem log_mul_sum_le_lintegral_of_geometric_shells
    {a b q T d R : ℝ} (ha : 0 < a) (hab : a < b) (hq : 0 < q)
    (hsep : b * q < a) (hT : 0 < T) (s : Finset ℕ)
    (w : ℕ → ℝ≥0∞) (F : ℝ → ℝ≥0∞)
    (hlower : ∀ n ∈ s, d ≤ a * (T * q ^ n))
    (hupper : ∀ n ∈ s, b * (T * q ^ n) ≤ R)
    (hbound : ∀ n ∈ s, ∀ r ∈ Icc (a * (T * q ^ n)) (b * (T * q ^ n)),
      w n ≤ F r) :
    ENNReal.ofReal (Real.log (b / a)) * (∑ n ∈ s, w n) ≤
      ∫⁻ r in Icc d R, F r
        ∂(volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)) := by
  let μ : Measure ℝ := volume.withDensity (fun r : ℝ => ENNReal.ofReal r⁻¹)
  let shell (n : ℕ) : Set ℝ := Icc (a * (T * q ^ n)) (b * (T * q ^ n))
  have hb : 0 < b := ha.trans hab
  have hq1 : q < 1 := by
    apply (mul_lt_mul_iff_right₀ hb).mp
    simpa only [mul_one] using hsep.trans hab
  have hgap (m n : ℕ) (hmn : m < n) :
      b * (T * q ^ n) < a * (T * q ^ m) := by
    have hp := pow_le_pow_of_le_one hq.le hq1.le (Nat.succ_le_of_lt hmn)
    calc
      b * (T * q ^ n) ≤ b * (T * q ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hT.le) hb.le
      _ = (b * q) * (T * q ^ m) := by rw [pow_succ]; ring
      _ < a * (T * q ^ m) :=
        mul_lt_mul_of_pos_right hsep (mul_pos hT (pow_pos hq m))
  have hdis : Set.PairwiseDisjoint (↑s : Set ℕ) shell := by
    intro m _hm n _hn hmn
    apply Set.disjoint_left.mpr
    intro r hrm hrn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact (not_lt_of_ge (hrm.1.trans hrn.2)) (hgap m n h)
    · exact (not_lt_of_ge (hrn.1.trans hrm.2)) (hgap n m h)
  have hmass (n : ℕ) : μ (shell n) = ENNReal.ofReal (Real.log (b / a)) := by
    have hscale : 0 < T * q ^ n := mul_pos hT (pow_pos hq n)
    dsimp only [μ, shell]
    rw [volume_withDensity_inv_Icc (mul_pos ha hscale)
      (mul_le_mul_of_nonneg_right hab.le hscale.le)]
    congr 2
    exact mul_div_mul_right b a hscale.ne'
  have hsub : (⋃ n ∈ s, shell n) ⊆ Icc d R := by
    refine iUnion_subset fun n => iUnion_subset fun hn => ?_
    exact Icc_subset_Icc (hlower n hn) (hupper n hn)
  calc
    ENNReal.ofReal (Real.log (b / a)) * (∑ n ∈ s, w n) =
        ∑ n ∈ s, w n * μ (shell n) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _hn
      rw [hmass, mul_comm]
    _ ≤ ∑ n ∈ s, ∫⁻ r in shell n, F r ∂μ := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_Icc (hbound n hn)
    _ = ∫⁻ r in ⋃ n ∈ s, shell n, F r ∂μ :=
      (lintegral_biUnion_finset hdis (fun _ _ => measurableSet_Icc) F).symm
    _ ≤ ∫⁻ r in Icc d R, F r ∂μ := lintegral_mono_set hsub

end MeasureTheory
