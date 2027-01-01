/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockReference

/-! # The bounded initial trace and concavity in the original clock -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- One fixed measure with full support suffices. Only a lower
bound for the initial trace is needed. No value at zero is prescribed. -/
def nativeDiscClockInitialContract : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X)
    [Measure.IsOpenPosMeasure μ] (f : ℝ → X → ℝ) (u : X → ℝ) (T s d C K : ℝ),
    0 < s → 2 * s < T → (∀ t ∈ Ioo 0 T, Continuous (f t)) →
    (∀ x, ConcaveOn ℝ (Ioo 0 T) (fun t => f t x - d * t * Real.log t)) →
    (∀ t ∈ Ico s T, ∀ x, |f t x| ≤ C) →
    (∀ᵐ x ∂μ, -K ≤ u x) → TendstoInMeasure μ f (𝓝[>] 0) u →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioo 0 T, ∀ x, |f t x| ≤ B

private lemma early_clock_bounds (F : ℝ → ℝ) (s T t b A : ℝ)
    (hc : ConcaveOn ℝ (Ioo 0 T) F) (hs : 2 * s < T)
    (ht : t ∈ Ioo 0 s) (hb : b ∈ Ioo 0 t)
    (h : ∀ r ∈ Ico s T, |F r| ≤ A) (hi : -A ≤ F b) :
    -A ≤ F t ∧ F t ≤ 3 * A := by
  have h₁ : s ∈ Ioo 0 T := ⟨ht.1.trans ht.2, by linarith [ht.1, ht.2]⟩
  have h₂ : 2 * s - t ∈ Ico s T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have ha := abs_le.mp (h s ⟨le_rfl, h₁.2⟩)
  constructor
  · exact (le_min hi ha.1).trans (hc.ge_on_segment
      ⟨hb.1, hb.2.trans (ht.2.trans h₁.2)⟩ h₁ (Icc_subset_segment ⟨hb.2.le, ht.2.le⟩))
  have hm := hc.2 (show t ∈ Ioo 0 T from ⟨ht.1, ht.2.trans h₁.2⟩)
    (show 2 * s - t ∈ Ioo 0 T from ⟨h₁.1.trans_le h₂.1, h₂.2⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1 / 2 * t + 1 / 2 * (2 * s - t) = s by ring] at hm
  linarith only [hm, ha.2, (abs_le.mp (h _ h₂)).1]

/-- Extract one sequence at zero, then close the pointwise estimate
at each positive time by spatial continuity on a dense set. -/
theorem native_disc_clock_initial : nativeDiscClockInitialContract := by
  intro X _ _ μ _ f u T s d C K hs hT hf hc hC hu hlim
  obtain ⟨σ, hσ, hae⟩ := hlim.exists_seq_tendsto_ae'
  have hc₀ : Continuous (fun t : ℝ => d * t * Real.log t) := by
    simp_rw [mul_assoc]
    exact continuous_const.mul Real.continuous_mul_log
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hc₀.continuousOn
  have bound (t : ℝ) (ht : t ∈ Ioo 0 T) : |d * t * Real.log t| ≤ |D| := by
    simpa only [Real.norm_eq_abs] using (hD t (Ioo_subset_Icc_self ht)).trans (le_abs_self _)
  let A := |K| + 1 + |C| + |D|
  refine ⟨3 * A + |D|, by unfold A; positivity, ?_⟩
  intro t ht x
  by_cases hst : s ≤ t
  · exact (hC t ⟨hst, ht.2⟩ x).trans (by
      unfold A
      linarith [le_abs_self C, abs_nonneg K, abs_nonneg D, abs_nonneg C])
  have good : ∀ᵐ y ∂μ, |f t y| ≤ 3 * A + |D| := by
    filter_upwards [hu, hae] with y hy hseq
    have he := hseq.eventually (eventually_gt_nhds (show -K - 1 < u y by linarith))
    obtain ⟨n, hn, hn'⟩ := ((hσ.eventually (Ioo_mem_nhdsGT ht.1)).and he).exists
    have hb : σ n ∈ Ioo 0 T := ⟨hn.1, hn.2.trans ht.2⟩
    have h := early_clock_bounds _ s T t (σ n) A (hc y) hT ⟨ht.1, lt_of_not_ge hst⟩ hn
      (by
        intro r hr
        exact (abs_sub _ _).trans ((add_le_add (hC r hr y)
          (bound r ⟨hs.trans_le hr.1, hr.2⟩)).trans (by
            unfold A
            linarith [le_abs_self C, abs_nonneg K])))
      (by
        unfold A
        linarith only [hn', (abs_le.mp (bound _ hb)).2, le_abs_self K, abs_nonneg C])
    have hp : 0 ≤ A := by unfold A; positivity
    exact abs_le.mpr ⟨by linarith only [h.1, (abs_le.mp (bound _ ht)).1, hp],
      by linarith only [h.2, (abs_le.mp (bound _ ht)).2]⟩
  have hcl : IsClosed {y | |f t y| ≤ 3 * A + |D|} :=
    isClosed_le (hf t ht).abs continuous_const
  exact hcl.closure_subset (Measure.dense_of_ae good x)

end DifferentialGeometry.PDE.RicciFlow
end
