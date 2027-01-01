/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCountableKernels
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelIntegralLimit
import RicciFlow.MeasureTheory.MetricVariance.FirstMoment
import RicciFlow.MeasureTheory.WassersteinOne.OptimalEmbeddedCoupling
import RicciFlow.MeasureTheory.Measure.ProbabilitySupport
import RicciFlow.Bamler.MetricFlow.CorrespondenceFiniteKernelCosts
import RicciFlow.MeasureTheory.WassersteinOne.SupportApproximationCouplings
/-! # Within-Cauchy subsequences from finite slice transport limits -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
/-- On a finite actual time domain, slice transport convergence, finite limiting
variance and common H-concentration produce an actual subsequence with uniform
within-correspondence Cauchy comparisons retaining EVERY time. -/
theorem exists_subseq_cauchy_within_of_finite_slice_limits
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A : Set ℝ} [Finite A]
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t, CompleteSpace (C.Space t)] [∀ t, SeparableSpace (C.Space t)]
    (hfull : ∀ (t : A) n, (t : ℝ) ∈ C.times n)
    {H : NNReal} (hH : ∀ n, (F n).IsHConcentrated H)
    (ρ : ∀ (t : A), ProbabilityMeasure (C.Space t))
    (hρ : ∀ (t : A), Tendsto (fun n => wassersteinOnePrimal
      (((μ n).probability ⟨t, C.subset_domain n (hfull t n)⟩).map
        (C.embedding n ⟨t, hfull t n⟩)) (ρ t)) atTop (𝓝 0))
    (hv : ∀ (t : A), metricVariance (ρ t : Measure (C.Space t)) (ρ t) ≠ ∞) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      (C.reindex κ).fDistanceWithin i j (μ (κ i)) (μ (κ j)) A ≤ ENNReal.ofReal ε := by
  let K := {p : A × A // p.1 ≤ p.2}
  obtain ⟨κ, hκ, hb⟩ := C.exists_subseq_kernels_between_supports_countable μ
    (fun p : K => p.1.1) (fun p : K => p.1.2)
    (fun p n => hfull p.1.1 n) (fun p n => hfull p.1.2 n) (fun p => p.2) hH
    (fun p => ρ p.1.1) (fun p => ρ p.1.2)
    (fun p => tendsto_of_wassersteinOnePrimal_tendsto_zero (hρ p.1.1)) (fun p => hρ p.1.2)
  choose β hβ hβL hβrep hβlim using hb
  let (p : K) : IsMarkovKernel (β p) := hβ p
  let D := C.reindex κ
  let (t : A) : CompleteSpace (D.Space t) := inferInstanceAs (CompleteSpace (C.Space t))
  let (t : A) : SeparableSpace (D.Space t) := inferInstanceAs (SeparableSpace (C.Space t))
  let Y (t : A) : Type v := (ρ t : Measure (C.Space t)).support
  let ν (t : A) : ProbabilityMeasure (Y t) := (ρ t).onSupport
  let p (s t : A) (hst : s ≤ t) (y : Y t) : ProbabilityMeasure (D.Space s) :=
    ((β ⟨(s, t), hst⟩) y).toProbabilityMeasure.map Subtype.val
  have hp (s t : A) (hst : s ≤ t) : LipschitzWith 1
      (fun y => WassersteinOne.ofProbabilityMeasure (p s t hst y)) := by
    intro x y
    change wassersteinOnePrimal
      (((β ⟨(s, t), hst⟩) x).toProbabilityMeasure.map Subtype.val)
      (((β ⟨(s, t), hst⟩) y).toProbabilityMeasure.map Subtype.val) ≤ (1 : ℝ≥0∞) * edist x y
    rw [wassersteinOnePrimal_map_eq_of_complete_source _ _ isometry_subtype_coe]
    exact hβL ⟨(s, t), hst⟩ x y
  have hqexist (t : A) := exists_couplings_onSupport_of_tendsto_wassersteinOnePrimal
    (fun n => (μ (κ n)).probability ⟨t, D.subset_domain n (hfull t (κ n))⟩) (ρ t)
    (fun n => D.embedding n ⟨t, hfull t (κ n)⟩)
    (fun n => (D.isometry_embedding n _).isClosedEmbedding.measurableEmbedding)
    ((hρ t).comp hκ.tendsto_atTop)
  choose q hq hqcost hspatial using hqexist
  have hmoment (t : A) (y : Y t) : (∫⁻ z, edist z y ∂(ν t : Measure (Y t))) ≠ ∞ := by
    apply lintegral_edist_ne_top_of_metricVariance_self_ne_top
    have hmap : (ν t : Measure (Y t)).map (Subtype.val : Y t → C.Space t) =
        (ρ t : Measure (C.Space t)) :=
      congrArg (fun q : ProbabilityMeasure (C.Space t) => (q : Measure (C.Space t)))
        ((ρ t).onSupport_map_subtype)
    have he := metricVariance_map_isometry (ν t : Measure (Y t)) (ν t : Measure (Y t))
      (isometry_subtype_coe : Isometry (Subtype.val : Y t → C.Space t))
    rw [hmap] at he
    exact he.symm ▸ hv t
  have hweak (t : A) : Tendsto (fun n =>
      ((μ (κ n)).probability ⟨t, D.subset_domain n (hfull t (κ n))⟩).map
        (D.embedding n ⟨t, hfull t (κ n)⟩)) atTop (𝓝 (ρ t)) :=
    tendsto_of_wassersteinOnePrimal_tendsto_zero (X := C.Space t)
      ((hρ t).comp hκ.tendsto_atTop)
  have hlim (s t : A) (hst : s ≤ t) : Tendsto (fun n => ∫⁻ z, wassersteinOnePrimal
      (((F (κ n)).kernelProbability ⟨s, D.subset_domain n (hfull s (κ n))⟩
        ⟨t, D.subset_domain n (hfull t (κ n))⟩ hst z.1).map
          (D.embedding n ⟨s, hfull s (κ n)⟩)) (p s t hst z.2) ∂q t n) atTop (𝓝 0) := by
    obtain ⟨y₀⟩ := (ν t).nonempty
    apply D.tendsto_lintegral_mapped_kernel_of_point_approximations s t
      (fun n => hfull s (κ n)) (fun n => hfull t (κ n)) hst
      (Subtype.val : Y t → D.Space t) isometry_subtype_coe (p s t hst) (hp s t hst) ?_
      (fun n => (μ (κ n)).probability ⟨t, D.subset_domain n (hfull t (κ n))⟩)
      (ν t) y₀ (hmoment t y₀) (fun n => q t n) (fun n => hq t n) (hspatial t)
    intro y
    obtain ⟨xn, hxn⟩ := exists_tendsto_points_of_mem_support_map_limit
      (fun n => (μ (κ n)).probability ⟨t, D.subset_domain n (hfull t (κ n))⟩)
      (fun n => D.embedding n ⟨t, hfull t (κ n)⟩) (fun n => D.measurable_embedding n _)
      (μ := ρ t) (hweak t) (x := y.val) y.property
    exact ⟨xn, hxn, hβlim ⟨(s, t), hst⟩ y xn hxn⟩
  refine ⟨κ, hκ, ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := D.exists_comparisons_of_finite_kernel_cost_limits (fun n => μ (κ n))
    (fun t n => hfull t (κ n)) Y ν (fun n t => q t n) (fun n t => hq t n) p hp hlim hε
  refine ⟨N, ?_⟩
  intro i hi j hj
  obtain ⟨B, _⟩ := hN i hi j hj
  exact fDistanceWithin_le_of_comparison B
end Bamler.MetricFlow.Correspondence
