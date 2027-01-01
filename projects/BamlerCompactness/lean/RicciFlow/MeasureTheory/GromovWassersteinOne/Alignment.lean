/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.GromovWassersteinOne.OptimalCoupling
import RicciFlow.MeasureTheory.Measure.CouplingCompactness
import RicciFlow.MeasureTheory.Measure.LipschitzVanishingCost
/-! # Pushforward equality from pointwise alignment in varying ambients -/
open MeasureTheory ProbabilityMeasure Set Function TopologicalSpace Filter
open scoped ENNReal Topology
universe u
namespace MeasureTheory.ProbabilityMeasure
/-- A fixed measurable identification is forced by pointwise ambient alignment
and vanishing transport between two probabilities. No support or moment condition is needed. -/
theorem map_eq_of_pointwise_ambient_alignment
    {X Y : Type u} [MetricSpace X] [CompleteSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (e : ℕ → Metric.CommonEmbedding X Y) (f : X → Y) (hf : Measurable f)
    (halign : ∀ x, Tendsto (fun n => dist ((e n).left x) ((e n).right (f x)))
      atTop (𝓝 0))
    (hcost : Tendsto (fun n => (e n).cost μ ν) atTop (𝓝 0)) : μ.map f = ν := by
  let : SecondCountableTopology X := (e 0).isometry_left.isEmbedding.secondCountableTopology
  let : SecondCountableTopology Y := (e 0).isometry_right.isEmbedding.secondCountableTopology
  choose q hq heq using fun n => (e n).exists_coupling_cost_eq μ ν
  let qs (n : ℕ) : ProbabilityMeasure (X × Y) := ⟨q n, (hq n).isProbabilityMeasure⟩
  obtain ⟨qinf, hqinf, φ, hφ, hlim⟩ := (isCompact_setOf_isCoupling μ ν).tendsto_subseq
    (show ∀ n, (qs n : Measure (X × Y)).IsCoupling (μ : Measure X) (ν : Measure Y) from hq)
  have hcost' : Tendsto (fun n => ∫⁻ p, edist ((e (φ n)).left p.1)
      ((e (φ n)).right p.2) ∂(qs (φ n) : Measure (X × Y))) atTop (𝓝 0) := by
    change Tendsto (fun n => ∫⁻ p, edist ((e (φ n)).left p.1)
      ((e (φ n)).right p.2) ∂q (φ n)) atTop (𝓝 0)
    simpa only [heq, Function.comp_def] using hcost.comp hφ.tendsto_atTop
  have hgraph (p : X × Y) (hp : p ∈ (qinf : Measure (X × Y)).support) : f p.1 = p.2 := by
    have hlip (n : ℕ) : LipschitzWith 2
        (fun p : X × Y => dist ((e (φ n)).left p.1) ((e (φ n)).right p.2)) := by
      simpa only [mul_one, Function.comp_def, Function.uncurry, Prod.map] using
        LipschitzWith.dist.comp
          ((e (φ n)).isometry_left.prodMap (e (φ n)).isometry_right).lipschitzWith
    have hp0 := tendsto_zero_of_lipschitz_lintegral_tendsto_zero hlim hlip
      (fun _ _ => dist_nonneg)
      (by simpa only [← edist_dist, Function.comp_def] using hcost') hp
    have hsum := ((halign p.1).comp hφ.tendsto_atTop).add hp0
    have hzero : Tendsto (fun _ : ℕ => dist (f p.1) p.2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [add_zero] using hsum) (fun _ => dist_nonneg) (fun n => by
          calc
            dist (f p.1) p.2 =
                dist ((e (φ n)).right (f p.1)) ((e (φ n)).right p.2) :=
              ((e (φ n)).isometry_right.dist_eq _ _).symm
            _ ≤ dist ((e (φ n)).right (f p.1)) ((e (φ n)).left p.1) +
                dist ((e (φ n)).left p.1) ((e (φ n)).right p.2) := dist_triangle _ _ _
            _ = _ := by rw [dist_comm ((e (φ n)).right (f p.1))]; rfl)
    exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hzero)
  have hae : ∀ᵐ p ∂(qinf : Measure (X × Y)), f p.1 = p.2 := by
    filter_upwards [(qinf : Measure (X × Y)).support_mem_ae] with p hp
    exact hgraph p hp
  apply ProbabilityMeasure.toMeasure_injective
  change (μ : Measure X).map f = (ν : Measure Y)
  rw [← hqinf.fst_eq, Measure.fst, Measure.map_map hf measurable_fst, ← hqinf.snd_eq]
  exact Measure.map_congr hae
end MeasureTheory.ProbabilityMeasure
