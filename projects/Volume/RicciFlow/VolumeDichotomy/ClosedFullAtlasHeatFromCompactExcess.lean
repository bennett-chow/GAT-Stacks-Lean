/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTwoPoleCompactTestLimit

/-! # Sharp heat comparison across a full-measure atlas

The cost of a compact cutoff is an ordinary earlier-slice integral. For a
fixed pair of later chart poles the comparison constant may grow when the
comparison radius approaches their distance. We first remove the cutoffs at
a fixed radius, then pass to the distance, then use full support at the poles.
-/
noncomputable section
open Set Filter Function MeasureTheory Bamler
open scoped Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- Pass from quantitative comparisons on the chart images to sharp heat
comparison at every later pole, using one sequence of earlier cutoffs. -/
theorem closedSlice_all_pole_heat_of_compact_excess
    {I : Set ℝ} (Q : MetricFlowPair.{u} I) (s t : Q.times) (hst : s < t)
    {U : Type*} [MeasurableSpace U] (e : U → Q.flow.Slice s) (he : MeasurableEmbedding e)
    (f : U → ℝ) (hf : Measurable f) (B : ℝ) (hB : 0 ≤ B) (bf : ∀ x, |f x| ≤ B)
    (v : ℕ → U → ℝ) (mv : ∀ i, Measurable (v i)) (bv : ∀ i x, |v i x| ≤ B)
    (plateau : ∀ a : Q.flow.Slice t, ∀ᵐ x ∂(Q.flow.kernel s t hst.le a).comap e,
      ∀ᶠ i in atTop, v i x = f x)
    (L : ℝ≥0) (slope err : ℕ → ℝ) (hl : Tendsto slope atTop (𝓝 (L : ℝ)))
    (small : Tendsto err atTop (𝓝 0)) (W : Set (Q.flow.Slice t)) (mW : MeasurableSet W)
    (mass : (Q.conjugate.probability t : Measure (Q.flow.Slice t)) W = 1)
    (compare : ∀ a ∈ W, ∀ b ∈ W, ∀ r : ℝ≥0, dist a b < r → ∃ C : ℝ, ∀ᶠ i in atTop,
      |(∫ x, e.extend (v i) 0 x ∂Q.flow.kernel s t hst.le a) -
        ∫ x, e.extend (v i) 0 x ∂Q.flow.kernel s t hst.le b| ≤ (slope i + C * err i) * r) :
    LipschitzWith L (fun a => ∫ x, e.extend f 0 x ∂Q.flow.kernel s t hst.le a) := by
  have bound (z : Q.flow.Slice s) : |e.extend f 0 z| ≤ B := by
    by_cases hz : z ∈ range e
    · obtain ⟨x,rfl⟩ := hz
      rw [he.injective.extend_apply]
      exact bf x
    · rw [extend_apply' _ _ _ hz]
      exact (abs_zero.le.trans hB)
  apply closedSlice_lipschitz_heat_of_ae_pole_pairs Q s t hst (e.extend f 0)
    (he.measurable_extend hf measurable_const) B bound L
  let μ := (Q.conjugate.probability t : Measure (Q.flow.Slice t))
  have all : ∀ᵐ a ∂μ, a ∈ W := (mem_ae_iff_prob_eq_one mW).mpr mass
  have heat (a : Q.flow.Slice t) := by
    let : IsProbabilityMeasure (Q.flow.kernel s t hst.le a) :=
      (Q.flow.kernelProbability s t hst.le a).property
    exact closedSlice_integrals_of_bounded_extended_tests e he (Q.flow.kernel s t hst.le a)
      f v mv B bv (plateau a)
  filter_upwards [all] with a ha
  filter_upwards [all] with b hb
  exact closedSlice_two_pole_heat_bound_of_compact_approximation _ dist_nonneg _ _ _
    _ _ slope err (heat a) (heat b) hl small (compare a ha b hb)

end RicciFlow.VolumeDichotomy
