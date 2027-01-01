/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the prescribed trace on the resolution.
-/
import RicciFlow.Analysis.Elliptic.TraceInMeasure
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The upper trace and a common error bound

Use the smooth resolution volume both for the prescribed trace and for
domination of the corrected ball averages. The two one-sided estimates
then give a scalar error bound which restricts to every common open.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace MMPCheck

/-- A continuous initial value, a common upper bound and the local
submean inequalities exclude upper excursions on the compact resolution. -/
theorem resolution_upper {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    [BorelSpace M] [CompactSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F : ℝ → M → ℝ} {U : M → ℝ} {T C : ℝ}
    (hT : 0 < T) (hU : Continuous U) (hF : ∀ t ∈ Ioo 0 T, Continuous (F t))
    (bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, F t x ≤ C)
    (trace : TendstoInMeasure μ F (𝓝[>] 0) U)
    (means : HasCorrectedMeans (𝓝[>] 0) id μ (fun t _ => F t)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, F t x - U x ≤ ε := by
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hU.continuousOn
  have bd : ∀ᶠ t in 𝓝[>] (0 : ℝ), Measurable (F t) ∧
      ∀ x, F t x - U x ≤ |C| + |L| + 1 := by
    filter_upwards [Ioo_mem_nhdsGT hT, bound] with t ht hb
    refine ⟨(hF t ht).measurable, fun x => ?_⟩
    have hx : |U x| ≤ L := by
      simpa only [Real.norm_eq_abs] using hL x (mem_univ _)
    linarith only [(abs_le.mp hx).1, hb x, le_abs_self C, le_abs_self L]
  intro ε hε
  have up := trace.upper_of_submeans (means.trace_means ⟨U, hU, rfl⟩) hU.measurable
    (by positivity : 0 < |C| + |L| + 1) bd hε
  filter_upwards [up] with t ht
  intro x
  linarith only [ht x]

/-- Measure the worst absolute error on each slice. Adjoining zero
also handles an empty set of labels. Only small positive times matter. -/
theorem resolution_modulus {M : Type*} {F : ℝ → M → ℝ} {U : M → ℝ}
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, F t x - U x ≤ ε)
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, U x - F t x ≤ ε) :
    ∃ ε : ℝ → ℝ, Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |F t x - U x| ≤ ε t := by
  let S (t : ℝ) : Set ℝ := insert 0 (range fun x => |F t x - U x|)
  have zero (t : ℝ) : 0 ∈ S t := mem_insert _ _
  have small (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ S t, r ≤ δ := by
    filter_upwards [upper δ hδ, lower δ hδ] with t hu hl
    intro r hr
    rcases mem_insert_iff.mp hr with rfl | ⟨x, rfl⟩
    · exact hδ.le
    · exact abs_le.mpr ⟨by linarith only [hl x], hu x⟩
  refine ⟨fun t => sSup (S t), Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro δ hδ
    filter_upwards [small _ (half_pos hδ)] with t ht
    have hb : BddAbove (S t) := ⟨δ / 2, by intro r hr; exact ht r hr⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup hb (zero t))]
    exact (csSup_le ⟨0, zero t⟩ ht).trans_lt (half_lt_self hδ)
  · filter_upwards [small 1 zero_lt_one] with t ht
    have hb : BddAbove (S t) := ⟨1, by intro r hr; exact ht r hr⟩
    intro x
    exact le_csSup hb (mem_insert_of_mem _ (mem_range_self x))

end MMPCheck
