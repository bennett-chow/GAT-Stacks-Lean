/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.WeakConditioning
import CheegerColdingNaber.Topology.MetricSpace.L2Product

/-! Weak finite restrictions of an actual Euclidean product measure give uniform strips.
Box containment and null frontier are checked on the same measure; early zero masses are allowed. -/

noncomputable section
open Set Metric Filter MeasureTheory WithLp
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace MeasureTheory
variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
  [MeasurableSpace (WithLp 2 (ℝ × Y))] [BorelSpace (WithLp 2 (ℝ × Y))]

/-- Original finite restrictions give compact-uniform strips after canonical conditioning. -/
theorem FiniteMeasure.eventually_l2Product_conditional_strip_lt_uniform_on_compact
    (ν : Measure (WithLp 2 (ℝ × Y))) (η : Measure Y) [SFinite η]
    (hprod : ν.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) = volume.prod η)
    {μs : ℕ → FiniteMeasure (WithLp 2 (ℝ × Y))} {μ : FiniteMeasure (WithLp 2 (ℝ × Y))}
    (hconv : Tendsto μs atTop (𝓝 μ))
    {W : Set (WithLp 2 (ℝ × Y))} (hrestrict : (μ : Measure _) = ν.restrict W)
    (S : Set Y) (hS : MeasurableSet S) (hS0 : η S ≠ 0) (hSfin : η S ≠ ⊤)
    (a L : ℝ) (hL : 0 < L)
    (hfront : (volume.prod η) (frontier (Ioo (a - L) (a + L) ×ˢ S)) = 0)
    (hsub : (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) ⁻¹'
      (Ioo (a - L) (a + L) ×ˢ S) ⊆ W)
    {K : Set ℝ} (hK : IsCompact K) (r : ℝ) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ K,
      ((((μs i).map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y)).restrict
        (Ioo (a - L) (a + L) ×ˢ S)).normalize : Measure (ℝ × Y))
          {z | |z.1 - t| ≤ r} < ENNReal.ofReal (r / L + ε) := by
  let h := homeomorphProd (2 : ℝ≥0∞) ℝ Y
  have hf : Measurable (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) := h.continuous.measurable
  have hemb : MeasurableEmbedding (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y) :=
    h.measurableEmbedding
  have hweak : Tendsto (fun i => (μs i).map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y))
      atTop (𝓝 (μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y))) :=
    (FiniteMeasure.continuous_map h.continuous).continuousAt.tendsto.comp hconv
  have hlocal : ((μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y)) : Measure (ℝ × Y)).restrict
      (Ioo (a - L) (a + L) ×ˢ S) =
      (volume.prod η).restrict (Ioo (a - L) (a + L) ×ˢ S) := by
    rw [FiniteMeasure.toMeasure_map, hrestrict, Measure.restrict_map hf
      (measurableSet_Ioo.prod hS), Measure.restrict_restrict_of_subset hsub,
      ← Measure.restrict_map hf (measurableSet_Ioo.prod hS), hprod]
  have hnull : ((μ.map (ofLp : WithLp 2 (ℝ × Y) → ℝ × Y)) : Measure (ℝ × Y))
      (frontier (Ioo (a - L) (a + L) ×ˢ S)) = 0 := by
    rw [FiniteMeasure.toMeasure_map, hrestrict, hemb.map_apply,
      Measure.restrict_apply (hf isClosed_frontier.measurableSet)]
    apply measure_mono_null inter_subset_left
    have hh := congrArg (fun m : Measure (ℝ × Y) =>
      m (frontier (Ioo (a - L) (a + L) ×ˢ S))) hprod
    rw [hemb.map_apply, hfront] at hh
    exact hh
  exact FiniteMeasure.eventually_conditional_product_strip_lt_uniform_on_compact
    η S hS0 hSfin hweak a L hL hnull (c := 1) (by norm_num) (by norm_num)
    (by simpa only [one_smul] using hlocal) hK r hr hε
end MeasureTheory
