/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.FiniteImageMass
import HarmonicMaps.Geometry.Reifenberg.LimitStopping

/-!
# Same-limit stabilization and mass under a positive cutoff floor

On an arbitrary subset of the unit ball with a fixed positive cutoff lower
bound, the SAME actual limit range agrees with every sufficiently late finite
image. Its restricted spherical measure is finite and has one all-ball bound.
The constant can depend on the floor. No comparison with a rebuilt construction
or uniform estimate as the floor tends to zero is asserted.
Source: working2026-10-26-v79, Chapter6, positive-cutoff mass lemma.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace Reifenberg.CutoffData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {c : E → ℝ} {M₁ M₂ : ℝ≥0}
  (d : CutoffData c M₁ M₂) {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E} (hF : IsReifenbergSubspaceFamily k δ c L)

/-- One positive lower bound for the cutoff on `S` supplies a single stage
after which the actual finite and limit images agree on all of `S`. The set
need not be closed or measurable, and the same data and family are retained. -/
theorem exists_stage_range_limitMap_inter_eq_finiteImage_of_cutoff_lower_bound
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {S : Set E} (hS : S ⊆ ball (0 : E) 1)
    {α : ℝ} (hα : 0 < α) (hfloor : ∀ z ∈ S, α ≤ c z) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      range (d.limitMap hF) ∩ S = d.finiteImage hF n ∩ S := by
  have ht : Tendsto (fun n : ℕ => 2 * (1 / 1000 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
        (by norm_num : (1 / 1000 : ℝ) < 1)).const_mul 2
  have hscale : ∀ᶠ n : ℕ in atTop, 2 * (1 / 1000 : ℝ) ^ n < α / 4 :=
    (tendsto_order.1 ht).2 (α / 4) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hscale
  refine ⟨N, ?_⟩
  intro n hn
  apply Set.ext
  intro z
  by_cases hzS : z ∈ S
  · have hcz : 0 < c z := hα.trans_le (hfloor z hzS)
    have hzball : z ∈ ball z (c z / 40) := mem_ball_self (by positivity)
    have hstage : 2 * (1 / 1000 : ℝ) ^ n ≤ c z / 4 :=
      (hN n hn).le.trans (div_le_div_of_nonneg_right (hfloor z hzS) (by norm_num))
    have hlocal := d.range_limitMap_inter_ball_eq_finiteImage hF hsmall n
      (hS hzS) hstage
    have hmem := Set.ext_iff.mp hlocal z
    simpa only [mem_inter_iff, hzS, hzball, and_true] using hmem
  · simp only [mem_inter_iff, hzS, and_false]

variable [MeasurableSpace E] [BorelSpace E]

/-- On a set in the unit ball with a uniform positive cutoff, the restricted
spherical measure of the SAME actual limit image is finite and satisfies one
rough bound at every ambient center and positive radius. The coefficient may
depend on the data, family and cutoff lower bound. -/
theorem range_limitMap_restrict_exists_all_ball_mass_bound_of_cutoff_lower_bound
    (hsmall : graphBound M₁ M₂ * δ ≤ 1 / 100000)
    {S : Set E} (hS : S ⊆ ball (0 : E) 1)
    {α : ℝ} (hα : 0 < α) (hfloor : ∀ z ∈ S, α ≤ c z) :
    ∃ B : ℝ≥0,
      ((Measure.sphericalHausdorffMeasure k : Measure E).restrict
        (range (d.limitMap hF) ∩ S)) univ < ∞ ∧
      ∀ x : E, ∀ r : ℝ, 0 < r →
        ((Measure.sphericalHausdorffMeasure k : Measure E).restrict
          (range (d.limitMap hF) ∩ S)) (ball x r) ≤
            (B : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
  obtain ⟨N, hN⟩ :=
    d.exists_stage_range_limitMap_inter_eq_finiteImage_of_cutoff_lower_bound
      hF hsmall hS hα hfloor
  have heq := hN N le_rfl
  obtain ⟨K, _, hball⟩ := d.finiteImage_exists_all_ball_mass_bound hF hsmall N
  have hsub : range (d.limitMap hF) ∩ S ⊆ d.finiteImage hF N ∩ ball (0 : E) 1 := by
    intro z hz
    have hz' : z ∈ d.finiteImage hF N ∩ S := heq ▸ hz
    exact ⟨hz'.1, hS hz.2⟩
  refine ⟨(2 * K * 2 ^ N) ^ k, ?_, ?_⟩
  · rw [Measure.restrict_apply_univ]
    exact (measure_mono hsub).trans_lt
      ((hball 0 1 (by norm_num)).trans_lt (by finiteness))
  · intro x r hr
    rw [Measure.restrict_apply measurableSet_ball]
    have hsub' : ball x r ∩ (range (d.limitMap hF) ∩ S) ⊆
        d.finiteImage hF N ∩ ball x r := by
      intro z hz
      have hz' : z ∈ d.finiteImage hF N ∩ S := heq ▸ hz.2
      exact ⟨hz'.1, hz.1⟩
    have h := (measure_mono hsub').trans (hball x r hr)
    simpa only [ENNReal.coe_pow] using h

end Reifenberg.CutoffData
end
