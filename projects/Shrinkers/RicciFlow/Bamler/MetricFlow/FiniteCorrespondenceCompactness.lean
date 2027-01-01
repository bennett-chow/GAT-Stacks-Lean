/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceDistance
import RicciFlow.MeasureTheory.MetricVariance.WeakConvergence
import RicciFlow.MeasureTheory.GromovWassersteinOne.CauchyRealization
import RicciFlow.Bamler.MetricFlow.CorrespondenceFiniteSliceLimits
import RicciFlow.MeasureTheory.GromovWassersteinOne.FiniteRealization
/-! # Actual finite correspondences from coordinatewise compactness -/
universe u v w q a
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
/-- Coordinatewise transport Cauchy behavior and actual uniform slice variance
bounds give one finite-time correspondence and a uniformly within-Cauchy subsequence. -/
theorem exists_finite_correspondence_cauchy_of_slice_cauchy
    {I : ℕ → Set ℝ} (F : ∀ n, MetricFlow.{u} (I n)) {A : Set ℝ} [Finite A]
    (μ : ∀ n, (F n).ConjugateHeatFlow) (hA : ∀ n, A ⊆ I n)
    {H : NNReal} (hH : ∀ n, (F n).IsHConcentrated H)
    (hc : ∀ t : A, CauchySeq (fun n => MetricProbabilitySpace.ofProbabilityMeasure
      ((μ n).probability ⟨t, hA n t.2⟩)))
    (V : A → NNReal)
    (hv : ∀ n (t : A), metricVariance
      ((μ n).probability ⟨t, hA n t.2⟩ : Measure ((F n).Slice ⟨t, hA n t.2⟩))
        ((μ n).probability ⟨t, hA n t.2⟩) ≤ V t) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧
      ∃ C : Correspondence.{u, u} (fun n => F (κ n)) A,
        (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, SeparableSpace (C.Space t)) ∧
        (∀ n, C.times n = A) ∧ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
          C.fDistanceWithin i j (μ (κ i)) (μ (κ j)) A ≤ ENNReal.ofReal ε := by
  let M (n : ℕ) (t : A) :=
    MetricProbabilitySpace.ofProbabilityMeasure ((μ n).probability ⟨t, hA n t.2⟩)
  obtain ⟨φ, hφ, L, e, he, hlim⟩ :=
    MetricProbabilitySpace.exists_subsequence_realization_finite_of_cauchy M hc
  let D : Correspondence.{u, u} (fun n => F (φ n)) A := {
    Space := fun t => ULift.{0} (L t).Space
    metric := fun t => inferInstanceAs (MetricSpace (ULift.{0} (L t).Space))
    times := fun _ => A
    subset_domain := fun n => hA (φ n)
    subset_ambient := fun _ => Subset.rfl
    embedding := fun n t x => ⟨e n t x⟩
    isometry_embedding := fun n t x y => he n t x y }
  let (t : A) : CompleteSpace (D.Space t) := inferInstanceAs (CompleteSpace (ULift.{0} (L t).Space))
  let (t : A) : SeparableSpace (D.Space t) :=
    (Homeomorph.ulift.symm.isQuotientMap).separableSpace
  let (t : A) : MeasurableSpace (D.Space t) := D.instMeasurableSpace t
  let (t : A) : BorelSpace (D.Space t) := D.instBorelSpace t
  let j (t : A) : (L t).Space → D.Space t := ULift.up
  have hj (t : A) : Isometry (j t) := fun _ _ => rfl
  let ρ (t : A) : ProbabilityMeasure (D.Space t) := (L t).probability.map (j t)
  have hρ (t : A) : Tendsto (fun n => wassersteinOnePrimal
      (((μ (φ n)).probability ⟨t, hA (φ n) t.2⟩).map (D.embedding n t)) (ρ t))
      atTop (𝓝 0) := by
    have heq (n : ℕ) : wassersteinOnePrimal
        (((μ (φ n)).probability ⟨t, hA (φ n) t.2⟩).map (D.embedding n t)) (ρ t) =
        wassersteinOnePrimal ((M (φ n) t).probability.map (e n t)) (L t).probability := by
      have hm : (((M (φ n) t).probability.map (e n t)).map (j t) :
          ProbabilityMeasure (D.Space t)) =
          ((μ (φ n)).probability ⟨t, hA (φ n) t.2⟩).map (D.embedding n t) :=
        ProbabilityMeasure.map_map (M (φ n) t).probability
          (hj t).continuous.measurable (he n t).continuous.measurable
      rw [← hm]
      exact wassersteinOnePrimal_map_eq_of_complete_source _ _ (hj t)
    exact (hlim t).congr (fun n => (heq n).symm)
  have hV (t : A) : metricVariance (ρ t : Measure (D.Space t)) (ρ t) ≠ ∞ := by
    have hw := tendsto_of_wassersteinOnePrimal_tendsto_zero (X := D.Space t) (hρ t)
    have hb : metricVariance (ρ t : Measure (D.Space t)) (ρ t) ≤ (V t : ℝ≥0∞) := by
      apply metricVariance_le_of_tendsto hw hw
      apply Eventually.of_forall
      intro n
      rw [ProbabilityMeasure.toMeasure_map,
        metricVariance_map_isometry _ _ (D.isometry_embedding n t)]
      exact hv (φ n) t
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hb
  obtain ⟨ψ, hψ, hh⟩ := D.exists_subseq_cauchy_within_of_finite_slice_limits
    (fun n => μ (φ n)) (fun t _ => t.2) (fun n => hH (φ n)) ρ hρ hV
  exact ⟨φ ∘ ψ, hφ.comp hψ, D.reindex ψ,
    (fun t => inferInstanceAs (CompleteSpace (D.Space t))),
    (fun t => inferInstanceAs (SeparableSpace (D.Space t))), (fun _ => rfl), hh⟩
end Bamler.MetricFlow
