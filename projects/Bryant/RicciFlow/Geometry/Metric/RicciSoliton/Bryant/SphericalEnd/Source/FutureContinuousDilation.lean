/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.DilatedTangent
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentRepresentative
import RicciFlow.Bamler.MetricFlow.TimeContinuityWitness

/-! # Future continuity at the actual times of a parabolically dilated measured tangent -/
noncomputable section
open Set Function Filter MeasureTheory ProbabilityTheory Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
universe u
namespace Bamler.MetricFlowPair
variable {I : Set ℝ} (V : MetricFlowPair.{u} I) (a : ℝ≥0) [NeZero a] (r : ℝ)

/-- The distinguished independent mean distance scales with exactly the length factor. -/
theorem meanDistance_parabolicRescale (t : parabolicTimes V.times a r) :
    (V.parabolicRescale a r).conjugate.meanDistance t =
      (a : ℝ)*V.conjugate.meanDistance (parabolicPreTime t) := by
  let μ := (V.conjugate.probability (parabolicPreTime t)).toMeasure
  let e := V.flow.parabolicRescaleEquiv a r t
  change (metricMeanDistance (μ.map e) (μ.map e)).toReal =
    (a:ℝ) * (metricMeanDistance μ μ).toReal
  rw [metricMeanDistance_map μ μ e e.measurable]
  simp only [e,edist_parabolicRescaleEquiv,lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    ENNReal.toReal_mul,ENNReal.coe_toReal,metricMeanDistance]

/-- Future-continuity is retained at every actual slice under a change of parabolic
units. The full-support measure witnessing continuity is transported with the flow. -/
theorem futureContinuous_parabolicRescale {H : ℝ≥0} (hH : V.flow.IsHConcentrated H)
    (hfin : ∀ t, V.conjugate.variance t ≠ ∞) (hf : V.flow.IsFutureContinuous) :
    (V.parabolicRescale a r).flow.IsFutureContinuous := by
  let W := V.parabolicRescale a r
  have hW := (V.flow.isHConcentrated_parabolicRescale_iff a r H).mpr hH
  have hWfin (t : parabolicTimes V.times a r) : W.conjugate.variance t ≠ ∞ := by
    let μ := (V.conjugate.probability (parabolicPreTime t)).toMeasure
    let e := V.flow.parabolicRescaleEquiv a r t
    change metricVariance (μ.map e) (μ.map e) ≠ ∞
    rw [metricVariance_map_of_edist_eq μ μ e.measurable (V.flow.edist_parabolicRescaleEquiv a r t)]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (hfin _)
  intro t
  let K := W.times ∩ Ici (t : ℝ)
  let s : V.times := parabolicPreTime t
  let J := V.times ∩ Ici (s : ℝ)
  let v : K → J := fun z => ⟨(parabolicPreTime (⟨z.1,z.2.1⟩ : W.times) : ℝ),
    (parabolicPreTime (⟨z.1,z.2.1⟩ : W.times)).2,
    parabolicPreTime_le_iff.mpr (show t ≤ (⟨z.1,z.2.1⟩ : W.times) from z.2.2)⟩
  have hv : Continuous v := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.sub continuous_const).div_const _
  let z₀ : K := ⟨t,t.2,show (t:ℝ) ≤ t from le_rfl⟩
  let y₀ : J := ⟨s,s.2,show (s:ℝ) ≤ s from le_rfl⟩
  let G := V.flow.restrict (inter_subset_left : J ⊆ V.times)
  let μ := V.conjugate.restrict V.flow (inter_subset_left : J ⊆ V.times)
  have hm : ContinuousAt (fun y : J => V.conjugate.meanDistance ⟨y.1,y.2.1⟩) y₀ :=
    hf s J Subset.rfl y₀.2 (μ.restrict G Subset.rfl) (fun y => hfin ⟨y.1,y.2.1⟩)
  let G' := W.flow.restrict (inter_subset_left : K ⊆ W.times)
  let ν := W.conjugate.restrict W.flow (inter_subset_left : K ⊆ W.times)
  apply G'.isTimeContinuousAt_of_fullSupport_conjugateHeatFlow
    (hW.restrict W.flow inter_subset_left) ν z₀ (fun y => hWfin ⟨y.1,y.2.1⟩) (W.fullSupport t)
  have hcomp := (hm.comp (x := z₀) (show ContinuousAt v z₀ from hv.continuousAt)).const_mul (a:ℝ)
  exact hcomp.congr (Eventually.of_forall fun y => (V.meanDistance_parabolicRescale a r
    (⟨y.1,y.2.1⟩ : W.times)).symm)

end Bamler.MetricFlowPair
