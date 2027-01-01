/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.HeatFlow
import Mathlib.MeasureTheory.Measure.Comap

/-! # Extending the regular heat-transport identity to singular poles -/
noncomputable section
open Set Function MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology ENNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Two full-mass regular charts suffice to check transport of the original measures.
The specified ambient map and regular map must commute on the same embeddings. -/
theorem measure_transport_of_full_mass_chart_maps
    {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {e : U → X} {j : V → Y} (emb : MeasurableEmbedding e) (emb' : MeasurableEmbedding j)
    (full : μ (range e) = 1) (full' : ν (range j) = 1) {F : X → Y} (mF : Measurable F)
    {D : U → V} (mD : Measurable D) (agree : F ∘ e = j ∘ D)
    (regular : (μ.comap e).map D = ν.comap j) : μ.map F = ν := by
  have left : (μ.comap e).map e = μ := (emb.map_comap μ).trans (Measure.restrict_eq_self_of_ae_mem
    ((mem_ae_iff_prob_eq_one emb.measurableSet_range).mpr full))
  have right : (ν.comap j).map j = ν := (emb'.map_comap ν).trans (Measure.restrict_eq_self_of_ae_mem
    ((mem_ae_iff_prob_eq_one emb'.measurableSet_range).mpr full'))
  calc
    μ.map F = ((μ.comap e).map e).map F := (congrArg (Measure.map F) left).symm
    _ = (μ.comap e).map (F ∘ e) := Measure.map_map mF emb.measurable
    _ = ((μ.comap e).map D).map j := agree ▸ (Measure.map_map emb'.measurable mD).symm
    _ = ν := (congrArg (Measure.map j) regular).trans right

/-- On the specified time slices, an identity of the pulled-back kernels at the dense
regular poles determines the transition law at every pole. This includes singular poles. -/
theorem kernel_transport_of_dense_regular_poles
    {I J : Set ℝ} (F : MetricFlow.{u} I) (G : MetricFlow.{v} J)
    {s t : I} {s' t' : J} (st : s ≤ t) (st' : s' ≤ t')
    {U V P : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {e : U → F.Slice s} {j : V → G.Slice s'} (emb : MeasurableEmbedding e)
    (emb' : MeasurableEmbedding j) (k : P → F.Slice t) (dense : DenseRange k)
    {φ : F.Slice s → G.Slice s'} {ψ : F.Slice t → G.Slice t'}
    (cφ : Continuous φ) (cψ : Continuous ψ) {D : U → V} (mD : Measurable D)
    (agree : φ ∘ e = j ∘ D)
    (mass : ∀ p, F.kernel s t st (k p) (range e) = 1)
    (mass' : ∀ p, G.kernel s' t' st' (ψ (k p)) (range j) = 1)
    (regular : ∀ p, ((F.kernel s t st (k p)).comap e).map D =
      (G.kernel s' t' st' (ψ (k p))).comap j) :
    ∀ x, (F.kernel s t st x).map φ = G.kernel s' t' st' (ψ x) := by
  let a := fun x => (F.kernelProbability s t st x).map φ
  let b := fun x => G.kernelProbability s' t' st' (ψ x)
  have ca : Continuous a := (ProbabilityMeasure.continuous_map cφ).comp
    (F.continuous_kernelProbability s t st)
  have cb : Continuous b := (G.continuous_kernelProbability s' t' st').comp cψ
  have equality : a = b := dense.equalizer ca cb (funext fun p => by
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [a,b,comp_apply,ProbabilityMeasure.toMeasure_map,
      MetricFlow.kernelProbability,Measure.coe_toProbabilityMeasure] using
      measure_transport_of_full_mass_chart_maps (F.kernel s t st (k p))
        (G.kernel s' t' st' (ψ (k p))) emb emb' (mass p) (mass' p) cφ.measurable mD agree
        (regular p))
  intro x
  have row := congrArg (ProbabilityMeasure.toMeasure (Ω := G.Slice s'))
    (congrFun equality x)
  simpa only [a,b,ProbabilityMeasure.toMeasure_map,
    MetricFlow.kernelProbability,Measure.coe_toProbabilityMeasure] using row

end RicciFlow.VolumeDichotomy
