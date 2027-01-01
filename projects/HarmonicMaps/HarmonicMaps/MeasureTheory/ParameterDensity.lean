/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Actual points of a parameter set in every small translated ball

At almost every point of an arbitrary parameter set, every fixed directional
ray is approximated to arbitrarily small relative error by points of that SAME
set. The measure is an actual Haar measure on the finite-dimensional parameter
space. Only a countable intersection over integer eccentricities is taken
before the direction and relative error are chosen.
-/

section

open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace MeasureTheory.Measure

/-- Almost every parameter point has actual points of the same set in every
sufficiently small ball centered at `x + t • v` with radius `ε * t`, uniformly
in the sense that the exceptional set is chosen before `v` and `ε`. -/
theorem ae_eventually_nonempty_inter_closedBall_add_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] (S : Set E) :
    ∀ᵐ x ∂μ.restrict S, ∀ v : E, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (S ∩ closedBall (x + t • v) (ε * t)).Nonempty := by
  have hden (n : ℕ) :=
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ S (n : ℝ)
  filter_upwards [ae_all_iff.mpr hden] with x hx
  intro v ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / ε)
  have hv : ‖v‖ ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn.le
  have htzero : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hscale : Tendsto (fun t : ℝ => ε * t)
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero] using tendsto_const_nhds.mul htzero
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos hε ht
  have hcontains : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      x ∈ closedBall (x + t • v) ((n : ℝ) * (ε * t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change dist x (x + t • v) ≤ (n : ℝ) * (ε * t)
    rw [dist_eq_norm, show x - (x + t • v) = -(t • v) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    calc
      t * ‖v‖ ≤ t * ((n : ℝ) * ε) := mul_le_mul_of_nonneg_left hv ht.le
      _ = (n : ℝ) * (ε * t) := by ring
  have hlimit := hx n (fun t : ℝ => x + t • v) (fun t : ℝ => ε * t)
    hscale hcontains
  have hne := hlimit.eventually (eventually_ne_nhds (one_ne_zero : (1 : ℝ≥0∞) ≠ 0))
  filter_upwards [hne] with t ht
  by_contra hempty
  have hz : μ (S ∩ closedBall (x + t • v) (ε * t)) = 0 := by
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
  exact ht (by rw [hz, ENNReal.zero_div])

end MeasureTheory.Measure
end

end
