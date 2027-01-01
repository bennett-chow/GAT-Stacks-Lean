/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingIsometry
import RicciFlow.MeasureTheory.Measure.CouplingCompactness
import RicciFlow.MeasureTheory.Measure.LipschitzVanishingCost
import RicciFlow.MeasureTheory.Measure.SupportMap
import Mathlib.Tactic.NormNum

/-!
# Limits of couplings with vanishing ambient cost
-/

open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure
/-- If ambient coupling costs tend to zero, a subsequence converges weakly to
the graph of a measure-preserving isometry. Corresponding points also approach
each other in the varying ambients. This is journal Lemma 2.13 for p = 1. -/
theorem exists_isometryEquiv_of_coupling_cost_tendsto_zero
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    [(μ : Measure X).IsOpenPosMeasure] [(ν : Measure Y).IsOpenPosMeasure]
    (Z : ℕ → Type*) [∀ n, MetricSpace (Z n)]
    (f : ∀ n, X → Z n) (g : ∀ n, Y → Z n)
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n))
    (qs : ℕ → ProbabilityMeasure (X × Y))
    (hqs : ∀ n, (qs n : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y))
    (hcost : Tendsto (fun n => ∫⁻ p, edist (f n p.1) (g n p.2) ∂(qs n : Measure (X × Y)))
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e : X ≃ᵢ Y, μ.map e = ν ∧
      Tendsto (qs ∘ φ) atTop (𝓝 (μ.map (fun x => (x, e x)))) ∧
      ∀ x, Tendsto (fun n => dist (f (φ n) x) (g (φ n) (e x))) atTop (𝓝 0) := by
  obtain ⟨qinf, hqinf, φ, hφ, hlim⟩ := (isCompact_setOf_isCoupling μ ν).tendsto_subseq hqs
  have hdistlim : Tendsto (fun n => (qs n : Measure (X × Y)).distanceDistortion)
      atTop (𝓝 0) := by
    have htwocost : Tendsto (fun n => 2 *
        ∫⁻ p, edist (f n p.1) (g n p.2) ∂(qs n : Measure (X × Y))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hcost
        (Or.inr (show (2 : ℝ≥0∞) ≠ ∞ by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htwocost
      (fun _ => bot_le) (fun n => Measure.distanceDistortion_le
        (qs n : Measure (X × Y)) (hf n) (hg n))
  have hzero : (qinf : Measure (X × Y)).distanceDistortion = 0 :=
    le_antisymm ((distanceDistortion_le_liminf_of_tendsto hlim).trans_eq
      (hdistlim.comp hφ.tendsto_atTop).liminf_eq) bot_le
  obtain ⟨e, he, hgraph⟩ :=
    exists_isometryEquiv_graph_of_distanceDistortion_eq_zero μ ν hqinf hzero
  have hqeq : qinf = μ.map (fun x => (x, e x)) := Subtype.ext hgraph
  rw [hqeq] at hlim
  refine ⟨φ, hφ, e, he, hlim, ?_⟩
  intro x
  have hx : x ∈ (μ : Measure X).support := by rw [Measure.support_eq_univ]; trivial
  have hp := Measure.mem_support_map_of_continuous (μ : Measure X)
    (continuous_id.prodMk e.continuous) hx
  have hlip (n : ℕ) : LipschitzWith 2
      (fun p : X × Y => dist (f (φ n) p.1) (g (φ n) p.2)) := by
    simpa only [mul_one, Function.comp_def, Function.uncurry, Prod.map] using
      LipschitzWith.dist.comp
      ((hf (φ n)).prodMap (hg (φ n))).lipschitzWith
  apply tendsto_zero_of_lipschitz_lintegral_tendsto_zero hlim hlip
    (fun _ _ => dist_nonneg) _ hp
  simpa only [← edist_dist, Function.comp_def] using hcost.comp hφ.tendsto_atTop
end MeasureTheory.ProbabilityMeasure
