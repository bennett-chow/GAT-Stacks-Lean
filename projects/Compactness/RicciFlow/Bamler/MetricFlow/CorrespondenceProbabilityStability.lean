/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceRetainedSliceBound
import RicciFlow.MeasureTheory.MetricVariance.VariableBoundLimit
import RicciFlow.Bamler.Compactness.Stability
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
/-! # Actual retained-slice probability and moment stability -/
universe u v w
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology
open Set MeasureTheory MeasureTheory.ProbabilityMeasure Filter TopologicalSpace
open scoped ENNReal Topology
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}
/-- Within-convergence retaining t implies weak convergence of the ACTUAL
embedded distinguished probabilities at t. Separability of this ambient slice
suffices; no moments or ambient completeness are required. -/
theorem tendsto_mappedProbability_of_tendsto_within
    (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (φ : ℕ → ι) (j : ι) (t : A) [SeparableSpace (C.Space t)]
    (ht : ∀ n, (t : ℝ) ∈ C.times (φ n)) (htj : (t : ℝ) ∈ C.times j)
    (htJ : (t : ℝ) ∈ J)
    (hd : Tendsto (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) J) atTop (𝓝 0)) :
    Tendsto (fun n => ((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩).map
      (C.embedding (φ n) ⟨t, ht n⟩)) atTop
        (𝓝 (((μ j).probability ⟨t, C.subset_domain j htj⟩).map (C.embedding j ⟨t, htj⟩))) := by
  apply tendsto_of_wassersteinOnePrimal_tendsto_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun _ => bot_le) (fun n => C.wassersteinOnePrimal_le_fDistanceWithin_of_retained
      (φ n) j (μ (φ n)) (μ j) ⟨t, ht n, htj⟩ htJ)

/-- An eventual, converging numerical variance bound passes to the actual
retained target probability under within-convergence, including infinite bounds. -/
theorem variance_le_of_tendsto_within
    (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (φ : ℕ → ι) (j : ι) (t : A) [SeparableSpace (C.Space t)]
    (ht : ∀ n, (t : ℝ) ∈ C.times (φ n)) (htj : (t : ℝ) ∈ C.times j)
    (htJ : (t : ℝ) ∈ J)
    (hd : Tendsto (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) J) atTop (𝓝 0))
    {b : ℕ → ℝ≥0∞} {bLimit : ℝ≥0∞} (hb : Tendsto b atTop (𝓝 bLimit))
    (hv : ∀ᶠ n in atTop, metricVariance
      ((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩ :
        Measure ((F (φ n)).Slice ⟨t, C.subset_domain (φ n) (ht n)⟩))
      ((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩) ≤ b n) :
    metricVariance ((μ j).probability ⟨t, C.subset_domain j htj⟩ :
        Measure ((F j).Slice ⟨t, C.subset_domain j htj⟩))
      ((μ j).probability ⟨t, C.subset_domain j htj⟩) ≤ bLimit := by
  have hw := C.tendsto_mappedProbability_of_tendsto_within μ φ j t ht htj htJ hd
  have hm := metricVariance_le_of_tendsto_bound hw hw hb (hv.mono fun n hn => by
    simpa only [ProbabilityMeasure.toMeasure_map,
      metricVariance_map_isometry _ _ (C.isometry_embedding (φ n) ⟨t, ht n⟩)] using hn)
  simpa only [ProbabilityMeasure.toMeasure_map,
    metricVariance_map_isometry _ _ (C.isometry_embedding j ⟨t, htj⟩)] using hm

/-- The exact variance and closed-ball mass bounds pass from eventual actual
source probabilities to the actual target at a retained time. Use complete
separable common ambient weak stability and exact isometric invariance. -/
theorem hasVarianceMassBounds_of_tendsto_within
    (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (φ : ℕ → ι) (j : ι) (t : A)
    [CompleteSpace (C.Space t)] [SeparableSpace (C.Space t)]
    (ht : ∀ n, (t : ℝ) ∈ C.times (φ n)) (htj : (t : ℝ) ∈ C.times j)
    (htJ : (t : ℝ) ∈ J)
    (hd : Tendsto (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) J) atTop (𝓝 0))
    {r : ℝ} {V : NNReal} {b : ℝ → ℝ}
    (hv : ∀ᶠ n in atTop, Compactness.HasVarianceMassBounds
      ((μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩) r V b) :
    Compactness.HasVarianceMassBounds ((μ j).probability ⟨t, C.subset_domain j htj⟩) r V b := by
  have hw := C.tendsto_mappedProbability_of_tendsto_within μ φ j t ht htj htJ hd
  have hm := Compactness.hasVarianceMassBounds_of_tendsto hw (hv.mono fun n hn =>
    (Compactness.hasVarianceMassBounds_map_isometry _
      (C.isometry_embedding (φ n) ⟨t, ht n⟩) r V b).mpr hn)
  exact (Compactness.hasVarianceMassBounds_map_isometry _
    (C.isometry_embedding j ⟨t, htj⟩) r V b).mp hm
end Bamler.MetricFlow.Correspondence
