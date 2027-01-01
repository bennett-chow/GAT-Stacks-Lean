/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Local upper ball growth gives direct domination by Hausdorff measure.
The fixed-tolerance null criterion avoids assuming that rectifiability alone
controls upper Minkowski content. No compactness or curvature is assumed. -/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
/-- Positive-radius open-ball bounds pass to strictly interior closed balls,
including radius zero, by continuity of the polynomial bound. -/
theorem closedBall_bound_of_ball_bound (μ : Measure X) (k : ℕ) (C : ℝ≥0)
    (x : X) {R r : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hbound : ∀ t : ℝ, 0 < t → t ≤ R →
      μ (ball x t) ≤ (C : ℝ≥0∞) * ENNReal.ofReal t ^ k) :
    μ (closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ k := by
  have hlim : Tendsto (fun t : ℝ => (C : ℝ≥0∞) * ENNReal.ofReal t ^ k)
      (𝓝[>] r) (𝓝 ((C : ℝ≥0∞) * ENNReal.ofReal r ^ k)) :=
    ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
      ((ENNReal.continuous_pow k).comp ENNReal.continuous_ofReal)).continuousAt.tendsto.mono_left
        inf_le_left
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hrR).filter_mono inf_le_left] with t ht htR
  exact (measure_mono (closedBall_subset_ball ht)).trans
    (hbound t (hr.trans_lt ht) htR.le)

/-- Uniform closed-ball growth at centers in a measurable set controls the
measure restricted to that set by its Hausdorff measure. -/
theorem restrict_le_hausdorffMeasure_of_closedBall_bound (μ : Measure X) (k : ℕ)
    {S : Set X} (hS : MeasurableSet S) (C : ℝ≥0) (hC : 0 < C)
    {R : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ S, ∀ r : ℝ, 0 ≤ r → r ≤ R →
      μ (closedBall x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    μ.restrict S ≤ (C : ℝ≥0∞) • (μH[(k : ℝ)]).restrict S := by
  have hglobal : μ.restrict S ≤ (C : ℝ≥0∞) • μH[(k : ℝ)] := by
    apply le_trans (Measure.le_mkMetric
      (fun d => (C : ℝ≥0∞) * d ^ (k : ℝ)) (μ.restrict S)
      (ENNReal.ofReal R) (ENNReal.ofReal_pos.mpr hR) ?_)
    · exact Measure.mkMetric_mono_smul ENNReal.coe_ne_top
        (ENNReal.coe_ne_zero.mpr hC.ne') (Eventually.of_forall (fun _ => le_rfl))
    · intro t ht
      rw [Measure.restrict_apply' hS]
      by_cases hne : (t ∩ S).Nonempty
      · obtain ⟨x, hxt, hxS⟩ := hne
        have hfin : ediam t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht
        have hdR : diam t ≤ R := ENNReal.toReal_le_of_le_ofReal hR.le ht
        calc
          μ (t ∩ S) ≤ μ (closedBall x (diam t)) := measure_mono (fun y hy =>
            dist_le_diam_of_mem' hfin hy.1 hxt)
          _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal (diam t) ^ k :=
            hbound x hxS _ diam_nonneg hdR
          _ = (C : ℝ≥0∞) * ediam t ^ (k : ℝ) := by
            rw [diam, ENNReal.ofReal_toReal hfin, ENNReal.rpow_natCast]
      · simp [not_nonempty_iff_eq_empty.mp hne]
  have hh := Measure.restrict_mono (Subset.rfl : S ⊆ S) hglobal
  simpa only [Measure.restrict_restrict hS, inter_self, Measure.restrict_smul] using hh

/-- The same comparison using only positive-radius open-ball hypotheses. -/
theorem restrict_le_hausdorffMeasure_of_ball_bound (μ : Measure X) (k : ℕ)
    {S : Set X} (hS : MeasurableSet S) (C : ℝ≥0) (hC : 0 < C)
    {R : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ R →
      μ (ball x r) ≤ (C : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    μ.restrict S ≤ (C : ℝ≥0∞) • (μH[(k : ℝ)]).restrict S := by
  apply restrict_le_hausdorffMeasure_of_closedBall_bound μ k hS C hC (half_pos hR)
  intro x hx r hr hrR
  exact closedBall_bound_of_ball_bound μ k C x hr (hrR.trans_lt (half_lt_self hR))
    (hbound x hx)

/-- A finite Hausdorff-measure set with uniformly subcritical local density
has measure zero. This uses one fixed constant, not a limit of tolerances. -/
theorem hausdorffMeasure_eq_zero_of_ball_bound_lt_one (k : ℕ)
    {S : Set X} (hS : MeasurableSet S) (hfin : μH[(k : ℝ)] S ≠ ⊤)
    (C : ℝ≥0) (hC : 0 < C) (hC1 : C < 1) {R : ℝ} (hR : 0 < R)
    (hbound : ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ R →
      (μH[(k : ℝ)]).restrict S (ball x r) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal r ^ k) :
    μH[(k : ℝ)] S = 0 := by
  have he := (restrict_le_hausdorffMeasure_of_ball_bound
    ((μH[(k : ℝ)]).restrict S) k hS C hC hR hbound) S
  simp only [Measure.restrict_apply' hS, inter_self, Measure.smul_apply, smul_eq_mul] at he
  by_contra hne
  have hlt : (C : ℝ≥0∞) * μH[(k : ℝ)] S < 1 * μH[(k : ℝ)] S :=
    ENNReal.mul_lt_mul_left hne hfin (by exact_mod_cast hC1)
  rw [one_mul] at hlt
  exact (not_lt_of_ge he) hlt

end MeasureTheory
