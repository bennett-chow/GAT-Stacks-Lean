/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.SupportedSmoothCoordinateTests
import CheegerColdingNaber.MeasureTheory.VaryingWeakL2Compactness
import CheegerColdingNaber.MeasureTheory.VaryingWeakL2ContinuousWeights
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Determining coordinate tests give all-index scalar weak convergence. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace MeasureTheory

/-- Bounded varying L2 data converge against every continuous ambient test if
their smooth moving-coordinate tests converge and the limiting coordinates
separate a compact full-measure set. The conclusion holds along all indices. -/
theorem tendsto_scalar_tests_of_determining_coordinate_tests
    {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μs : ∀ i, ProbabilityMeasure (X i)) (e : ∀ i, C(X i, Z))
    {ν : ProbabilityMeasure Z}
    (hμ : Tendsto (fun i => (μs i).map (e i)) atTop (𝓝 ν))
    {K : Set Z} (hK : IsCompact K) (hνK : ∀ᵐ z ∂(ν : Measure Z), z ∈ K)
    {k : ℕ} (q : ∀ i, C(X i, EuclideanSpace ℝ (Fin k)))
    (F : C(Z, EuclideanSpace ℝ (Fin k))) (hinj : Set.InjOn F K)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x, ‖q i x - F (e i x)‖ < ε)
    (b : ∀ i, Lp ℝ 2 (μs i : Measure (X i))) (w : Lp ℝ 2 (ν : Measure Z))
    {C : ℝ} (hb : ∀ᶠ i in atTop, ‖b i‖ ≤ C)
    (hcoord : ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      Tendsto (fun i => ∫ x, b i x * ψ (q i x) ∂(μs i : Measure (X i)))
        atTop (𝓝 (∫ z, w z * ψ (F z) ∂(ν : Measure Z)))) :
    ∀ T : C(Z, ℝ), Tendsto (fun i => ∫ x, b i x * T (e i x)
      ∂(μs i : Measure (X i))) atTop (𝓝 (∫ z, w z * T z ∂(ν : Measure Z))) := by
  have hbounded : BddAbove (range (fun i => ‖b i‖)) :=
    Filter.IsBoundedUnder.bddAbove_range ⟨C, hb⟩
  obtain ⟨B, hB⟩ := hbounded
  intro T
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨σ, w', hσ, _, ht⟩ := exists_weak_l2_subsequence_of_probability_map
    (fun i => μs (ns i)) (fun i => e (ns i)) (hμ.comp hns)
    (fun i => b (ns i)) (fun i => hB (mem_range_self (ns i)))
  have heq : w' = w := by
    apply Lp.eq_of_integral_mul_smooth_coordinates_eq_on (ν : Measure Z) hK hνK
      F F.continuous.continuousOn hinj
    intro ψ hψ
    have hweak := tendsto_integral_continuous_coordinate_weights
      (fun i => μs (ns (σ i))) (fun i => e (ns (σ i))) 0
      (fun i => q (ns (σ i))) F
      (fun ε hε => by
        simpa only [dist_eq_norm, Function.comp_apply] using!
          (hns.comp hσ.tendsto_atTop).eventually (hclose ε hε))
      (fun i => b (ns (σ i))) (ν : Measure Z) id w'
      (Eventually.of_forall fun i => hB (mem_range_self (ns (σ i)))) ht ψ hψ.continuous
    exact tendsto_nhds_unique hweak ((hcoord ψ hψ).comp (hns.comp hσ.tendsto_atTop))
  exact ⟨σ, by simpa only [heq] using ht T⟩
end MeasureTheory
