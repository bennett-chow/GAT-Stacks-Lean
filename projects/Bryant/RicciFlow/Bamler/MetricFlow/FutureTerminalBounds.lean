/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EventMassTransferUniform
import RicciFlow.Bamler.MetricFlow.Concentration
/-! # Event mass and variance bounds from a fixed strictly future probability
Times need only be eventually before the fixed terminal time. The limiting
time need not belong to the flow, and early probabilities may be arbitrary.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
/-- Reference event mass tending to zero transfers to a probability family
represented by backward evolution of one fixed strictly future probability.
No support, concentration, moment or countable-filter hypothesis is needed. -/
theorem tendsto_event_zero_of_future_representation
    {I : Set ℝ} (F : MetricFlow.{u} I) (ν : F.ConjugateHeatFlow)
    (T : I) (μT : ProbabilityMeasure (F.Slice T))
    {ι : Type v} (l : Filter ι) (s : ι → I)
    (μ : ∀ i, ProbabilityMeasure (F.Slice (s i)))
    (hrep : ∀ i (hi : s i ≤ T), (μ i : Measure (F.Slice (s i))) =
      F.kernel (s i) T hi ∘ₘ (μT : Measure (F.Slice T)))
    {a : ℝ} (ha : a < (T : ℝ))
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 a))
    (A : ∀ i, Set (F.Slice (s i))) (hA : ∀ i, MeasurableSet (A i))
    (hν : Tendsto (fun i => (ν.probability (s i) : Measure (F.Slice (s i))) (A i))
      l (𝓝 0)) :
    Tendsto (fun i => (μ i : Measure (F.Slice (s i))) (A i)) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let τ := ((T : ℝ) - a) / 2
  have hτ : 0 < τ := by dsimp [τ]; linarith
  obtain ⟨δ, hδ, hb⟩ := F.exists_pos_comp_event_bound T (ν.probability T) μT hτ hrR
  have hgap : ∀ᶠ i in l, τ ≤ (T : ℝ) - s i := by
    apply (((tendsto_const_nhds (x := (T : ℝ))).sub hs).eventually
      (lt_mem_nhds (show τ < (T : ℝ) - a by dsimp [τ]; linarith))).mono
    exact fun _ h => h.le
  filter_upwards [hgap, hν.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))]
    with i hgi hνi
  have hsi : s i < T := by change (s i : ℝ) < T; linarith
  have hn : (F.kernel (s i) T hsi.le ∘ₘ
      (ν.probability T : Measure (F.Slice T))) (A i) ≤ ENNReal.ofReal δ := by
    rw [← ν.reproduction (s i) T hsi.le]
    exact hνi.le
  rw [hrep i hsi.le]
  exact ((hb (s i) hsi hgi (A i) (hA i) hn).trans
    (by simpa using hrε)).le
end Bamler.MetricFlow
namespace Bamler.MetricFlow
/-- A finite-variance future terminal probability gives an eventual uniform
variance bound along times converging strictly below it. Early values of the
probability family are unconstrained outside its backward domain. -/
theorem eventually_variance_le_of_future_representation
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (T : I) (μT : ProbabilityMeasure (F.Slice T))
    (hfin : metricVariance (μT : Measure (F.Slice T)) μT ≠ ∞)
    {ι : Type v} (l : Filter ι) (s : ι → I)
    (μ : ∀ i, ProbabilityMeasure (F.Slice (s i)))
    (hrep : ∀ i (hi : s i ≤ T), (μ i : Measure (F.Slice (s i))) =
      F.kernel (s i) T hi ∘ₘ (μT : Measure (F.Slice T)))
    {a : ℝ} (ha : a < (T : ℝ))
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 a)) :
    ∃ V : ℝ≥0, ∀ᶠ i in l,
      metricVariance (μ i : Measure (F.Slice (s i))) (μ i) ≤ (V : ℝ≥0∞) := by
  let C := (metricVariance (μT : Measure (F.Slice T)) μT).toReal
  have hgap : 0 ≤ (T : ℝ) - a + 1 := by linarith
  let V : ℝ≥0 := ⟨C + (H : ℝ) * ((T : ℝ) - a + 1),
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg H.coe_nonneg hgap)⟩
  refine ⟨V, ?_⟩
  filter_upwards [hs.eventually (lt_mem_nhds (show a - 1 < a by linarith)),
    hs.eventually (gt_mem_nhds ha)] with i hlo hhi
  have hi : s i ≤ T := hhi.le
  rw [hrep i hi]
  calc
    _ ≤ metricVariance (μT : Measure (F.Slice T)) μT +
        ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - s i)) :=
      metricVariance_comp_kernel_le _ _ _ _ (hF (s i) T hi)
    _ ≤ metricVariance (μT : Measure (F.Slice T)) μT +
        ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - a + 1)) :=
      add_le_add le_rfl (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left
          (show (T : ℝ) - s i ≤ (T : ℝ) - a + 1 by linarith) H.coe_nonneg))
    _ = (V : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      change _ = ENNReal.ofReal (C + (H : ℝ) * ((T : ℝ) - a + 1))
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg
        (mul_nonneg H.coe_nonneg hgap), ENNReal.ofReal_toReal hfin]
end Bamler.MetricFlow
