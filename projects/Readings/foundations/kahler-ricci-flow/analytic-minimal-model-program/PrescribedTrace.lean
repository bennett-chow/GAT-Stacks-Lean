/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.PrescribedLower
import RicciFlow.Analysis.Elliptic.TraceInMeasure

/-! # The prescribed solution has a uniform initial trace -/

open Filter Set Real
open scoped Topology

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y]
  {n : ℕ} {q : X → Y} {g : X → ℝ} {b : ℝ} {F D : ℝ × X → ℝ}

/-- Initial data in measure for the continuous problem. The corrected
means and the trace use the same finite volume of full support. The
reference and bounds are fixed, but the pole may depend on the start. -/
def HasMeasureStart (n : ℕ) (q : X → Y) (g : X → ℝ) (b : ℝ) (F D : ℝ × X → ℝ) : Prop :=
  ∃ (ρ : Measure X) (w : X → ℝ) (M m : ℝ),
    IsFiniteMeasure ρ ∧ ρ.IsOpenPosMeasure ∧ 0 < b ∧ 0 ≤ M ∧
    Continuous q ∧ (∃ f : Y → ℝ, Continuous f ∧ g = f ∘ q) ∧
    TendstoInMeasure ρ (fun t x => F (t, x)) (𝓝[>] 0) g ∧
    HasCorrectedMeans (𝓝[>] 0) q ρ (fun t _ x => F (t, x)) ∧
    Continuous w ∧ (∀ x, |w x| ≤ M) ∧
    (∀ r ∈ Ioo 0 b, ∀ x, |F (r, x)| ≤ M) ∧
    ∀ a ∈ Ioo 0 (b / 2), ∃ ℓ : X → ℝ,
      Continuous ℓ ∧ (∀ x, ℓ x ≤ 0) ∧ (∀ r, IsCompact {x | r ≤ ℓ x}) ∧
      ∀ t ∈ Ioc a (b / 2), Complex.HasStaticTimeForms n a t b m F D w ℓ

/-- The initial condition in measure suffices. In particular one
can use L¹ convergence without assuming any pointwise trace. -/
theorem HasMeasureStart.uniform [OpensMeasurableSpace X] [CompactSpace Y]
    (data : HasMeasureStart n q g b F D) (regular : Complex.HasRegularTimes b F D) :
    TendstoUniformly (fun t x => F (t, x)) g (𝓝[>] 0) := by
  obtain ⟨ρ, w, M, m, fin, openPos, hb, hM, cq, init, tr, means, cw, bw, bound, forms⟩ := data
  obtain ⟨f, cf, eq⟩ := init
  obtain ⟨L, size⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  have cg : Continuous g := eq.symm ▸ cf.comp cq
  have cv (t) (ht : t ∈ Ioo 0 b) : Continuous (fun x => F (t, x)) :=
    regular.values.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨ht, mem_univ x⟩)
  have early : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (b / 2) :=
    Ioo_mem_nhdsGT (half_pos hb)
  have bd : ∀ᶠ t in 𝓝[>] (0 : ℝ), Measurable (fun x => F (t, x)) ∧
      ∀ x, F (t, x) - g x ≤ M + |L| + 1 := by
    filter_upwards [early] with t ht
    have proper : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans (half_lt_self hb)⟩
    refine ⟨(cv t proper).measurable, fun x => ?_⟩
    have lo : |g x| ≤ L := by simpa [eq] using size (q x) (mem_univ _)
    linarith [le_abs_self L, abs_le.mp lo, abs_le.mp (bound t proper x)]
  let C := 8 * M / b + 2 * n * log b - m + 1
  have low (t) (ht : t ∈ Ioo 0 (b / 2)) : ∀ x, g x + lowerClock n C t ≤ F (t, x) := by
    apply tr.lower_of_clock cg (cv t ⟨ht.1, ht.2.trans (half_lt_self hb)⟩)
      (continuous_lowerClock _ _).continuousAt
    filter_upwards [Ioo_mem_nhdsGT ht.1] with a ha
    obtain ⟨ℓ, pole, neg, compact, law⟩ := forms a ⟨ha.1, ha.2.trans ht.2⟩
    exact regular.lower_clock ha.1 ha.2 ht.2.le hM
      (fun r hr => bound r ⟨ha.1.trans_le hr.1, hr.2.trans_lt (ht.2.trans (half_lt_self hb))⟩)
      cw bw pole neg compact (fun r hr => law r ⟨hr.1, hr.2.trans ht.2.le⟩)
  have lim : Tendsto (lowerClock n C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [lowerClock_zero] using
      ((continuous_lowerClock n C).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
  have up := tr.upper_of_submeans (means.trace_means ⟨f, cf, eq⟩) cg.measurable
    (by positivity : 0 < M + |L| + 1) bd (half_pos he)
  filter_upwards [early, up, lim.eventually (lt_mem_nhds (neg_lt_zero.mpr he))]
    with t ht hu hl
  intro x
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [low t ht x, hu x, show -ε < lowerClock n C t from hl]

end MeasureTheory
