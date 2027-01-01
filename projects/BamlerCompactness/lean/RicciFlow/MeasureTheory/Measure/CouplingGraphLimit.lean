/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.CouplingLimitIsometry
/-! # Fixed graph limits and ambient point alignment -/
open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure

/-- A prescribed weak coupling limit with vanishing ambient costs is the graph of a
measure-preserving isometry. No further subsequence changes the prescribed limit. -/
theorem exists_isometryEquiv_graph_of_coupling_tendsto_of_cost_tendsto_zero
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    [(μ : Measure X).IsOpenPosMeasure] [(ν : Measure Y).IsOpenPosMeasure]
    (Z : ℕ → Type*) [∀ n, MetricSpace (Z n)]
    (f : ∀ n, X → Z n) (g : ∀ n, Y → Z n)
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n))
    (qs : ℕ → ProbabilityMeasure (X × Y)) {q : ProbabilityMeasure (X × Y)}
    (hq : (q : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y))
    (hlim : Tendsto qs atTop (𝓝 q))
    (hcost : Tendsto (fun n => ∫⁻ p, edist (f n p.1) (g n p.2) ∂(qs n : Measure (X × Y)))
      atTop (𝓝 0)) :
    ∃ e : X ≃ᵢ Y, μ.map e = ν ∧ q = μ.map (fun x => (x, e x)) := by
  have hdistlim : Tendsto (fun n => (qs n : Measure (X × Y)).distanceDistortion)
      atTop (𝓝 0) := by
    have htwocost : Tendsto (fun n => 2 *
        ∫⁻ p, edist (f n p.1) (g n p.2) ∂(qs n : Measure (X × Y))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hcost
        (Or.inr (show (2 : ℝ≥0∞) ≠ ∞ by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htwocost
      (fun _ => bot_le) (fun n => Measure.distanceDistortion_le
        (qs n : Measure (X × Y)) (hf n) (hg n))
  have hzero : (q : Measure (X × Y)).distanceDistortion = 0 :=
    le_antisymm ((distanceDistortion_le_liminf_of_tendsto hlim).trans_eq
      hdistlim.liminf_eq) bot_le
  obtain ⟨e, he, hgraph⟩ := exists_isometryEquiv_graph_of_distanceDistortion_eq_zero μ ν hq hzero
  exact ⟨e, he, Subtype.ext hgraph⟩

/-- Weak convergence to an isometry graph and vanishing ambient cost align every
corresponding point. The original filter and actual ambient maps are retained. -/
theorem tendsto_ambient_distance_of_graph_tendsto
    {X Y ι : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y]
    (μ : ProbabilityMeasure X) [(μ : Measure X).IsOpenPosMeasure]
    (Z : ι → Type*) [∀ n, MetricSpace (Z n)]
    (f : ∀ n, X → Z n) (g : ∀ n, Y → Z n)
    (hf : ∀ n, Isometry (f n)) (hg : ∀ n, Isometry (g n))
    (qs : ι → ProbabilityMeasure (X × Y)) {l : Filter ι}
    (e : X ≃ᵢ Y) (hlim : Tendsto qs l (𝓝 (μ.map (fun x => (x, e x)))))
    (hcost : Tendsto (fun n => ∫⁻ p, edist (f n p.1) (g n p.2) ∂(qs n : Measure (X × Y)))
      l (𝓝 0)) (x : X) :
    Tendsto (fun n => dist (f n x) (g n (e x))) l (𝓝 0) := by
  have hx : x ∈ (μ : Measure X).support := by rw [Measure.support_eq_univ]; trivial
  have hp := Measure.mem_support_map_of_continuous (μ : Measure X)
    (continuous_id.prodMk e.continuous) hx
  have hlip (n : ι) : LipschitzWith 2 (fun p : X × Y => dist (f n p.1) (g n p.2)) := by
    simpa only [mul_one, Function.comp_def, Function.uncurry, Prod.map] using
      LipschitzWith.dist.comp ((hf n).prodMap (hg n)).lipschitzWith
  apply tendsto_zero_of_lipschitz_lintegral_tendsto_zero hlim hlip
    (fun _ _ => dist_nonneg) _ hp
  simpa only [← edist_dist] using hcost
end MeasureTheory.ProbabilityMeasure
