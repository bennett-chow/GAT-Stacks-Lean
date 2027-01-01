/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceKernelConvergence
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.Bamler.MetricFlow.CorrespondenceRetainedSliceBound
import RicciFlow.MeasureTheory.MetricVariance.VariableBoundLimit
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import RicciFlow.MeasureTheory.WassersteinOne.PrimalTopology
import RicciFlow.MeasureTheory.Measure.SupportMap
/-! # Concentration at actual supported limit points -/
universe u v w
open Set MeasureTheory Filter
open scoped ENNReal Topology
open MeasureTheory.ProbabilityMeasure TopologicalSpace
namespace Bamler.MetricFlow.Correspondence
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ i, MetricFlow.{u} (I i)} {A J : Set ℝ}

/-- Concentrated source flows and within-convergence preserve the kernel
variance bound at two supported target points and retained ordered times.
Actual approximating source points and kernel-row limits are constructed, then
variance lower semicontinuity passes the converging terminal-distance bound. -/
theorem kernel_variance_le_of_tendsto_within
    (C : Correspondence.{u, v} F A) (μ : ∀ i, (F i).ConjugateHeatFlow)
    (φ : ℕ → ι) (j : ι) (s t : A)
    [SeparableSpace (C.Space s)] [SeparableSpace (C.Space t)]
    (hs : ∀ n, (s : ℝ) ∈ C.times (φ n)) (ht : ∀ n, (t : ℝ) ∈ C.times (φ n))
    (hsj : (s : ℝ) ∈ C.times j) (htj : (t : ℝ) ∈ C.times j)
    (hst : s ≤ t) (hsJ : (s : ℝ) ∈ J) (htJ : (t : ℝ) ∈ J)
    (hd : Tendsto (fun n => C.fDistanceWithin (φ n) j (μ (φ n)) (μ j) J) atTop (𝓝 0))
    {H : NNReal} (hH : ∀ n, (F (φ n)).IsHConcentrated H)
    (x y : (F j).Slice ⟨t, C.subset_domain j htj⟩)
    (hx : x ∈ ((μ j).probability ⟨t, C.subset_domain j htj⟩ : Measure _).support)
    (hy : y ∈ ((μ j).probability ⟨t, C.subset_domain j htj⟩ : Measure _).support) :
    metricVariance ((F j).kernel ⟨s, C.subset_domain j hsj⟩
        ⟨t, C.subset_domain j htj⟩ hst x)
      ((F j).kernel ⟨s, C.subset_domain j hsj⟩ ⟨t, C.subset_domain j htj⟩ hst y) ≤
        edist x y ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ))) := by
  let β n := (μ (φ n)).probability ⟨t, C.subset_domain (φ n) (ht n)⟩
  let η := ((μ j).probability ⟨t, C.subset_domain j htj⟩).map (C.embedding j ⟨t, htj⟩)
  have hprob : Tendsto (fun n => (β n).map (C.embedding (φ n) ⟨t, ht n⟩)) atTop (𝓝 η) := by
    apply tendsto_of_wassersteinOnePrimal_tendsto_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ => bot_le) (fun n => C.wassersteinOnePrimal_le_fDistanceWithin_of_retained
        (φ n) j (μ (φ n)) (μ j) ⟨t, ht n, htj⟩ htJ)
  have hxs : C.embedding j ⟨t, htj⟩ x ∈ (η : Measure (C.Space t)).support :=
    Measure.mem_support_map_of_continuous _ (C.continuous_embedding j ⟨t, htj⟩) hx
  have hys : C.embedding j ⟨t, htj⟩ y ∈ (η : Measure (C.Space t)).support :=
    Measure.mem_support_map_of_continuous _ (C.continuous_embedding j ⟨t, htj⟩) hy
  obtain ⟨xn, hxn⟩ := exists_tendsto_points_of_mem_support_map_limit β
    (fun n => C.embedding (φ n) ⟨t, ht n⟩) (fun n => C.measurable_embedding _ _) hprob hxs
  obtain ⟨yn, hyn⟩ := exists_tendsto_points_of_mem_support_map_limit β
    (fun n => C.embedding (φ n) ⟨t, ht n⟩) (fun n => C.measurable_embedding _ _) hprob hys
  let ρn n := ((F (φ n)).kernelProbability ⟨s, C.subset_domain (φ n) (hs n)⟩
    ⟨t, C.subset_domain (φ n) (ht n)⟩ hst (xn n)).map (C.embedding (φ n) ⟨s, hs n⟩)
  let σn n := ((F (φ n)).kernelProbability ⟨s, C.subset_domain (φ n) (hs n)⟩
    ⟨t, C.subset_domain (φ n) (ht n)⟩ hst (yn n)).map (C.embedding (φ n) ⟨s, hs n⟩)
  let ρ := ((F j).kernelProbability ⟨s, C.subset_domain j hsj⟩
    ⟨t, C.subset_domain j htj⟩ hst x).map (C.embedding j ⟨s, hsj⟩)
  let σ := ((F j).kernelProbability ⟨s, C.subset_domain j hsj⟩
    ⟨t, C.subset_domain j htj⟩ hst y).map (C.embedding j ⟨s, hsj⟩)
  have hρ : Tendsto ρn atTop (𝓝 ρ) := tendsto_of_wassersteinOnePrimal_tendsto_zero
    (C.tendsto_kernelTransportCost_of_supported_target μ φ j s t
      hs ht hsj htj hst hsJ htJ hd x hx xn hxn)
  have hσ : Tendsto σn atTop (𝓝 σ) := tendsto_of_wassersteinOnePrimal_tendsto_zero
    (C.tendsto_kernelTransportCost_of_supported_target μ φ j s t
      hs ht hsj htj hst hsJ htJ hd y hy yn hyn)
  have he (n : ℕ) : edist (C.embedding (φ n) ⟨t, ht n⟩ (xn n))
      (C.embedding (φ n) ⟨t, ht n⟩ (yn n)) = edist (xn n) (yn n) :=
    (C.isometry_embedding (φ n) ⟨t, ht n⟩).edist_eq _ _
  have hdxy : Tendsto (fun n => edist (xn n) (yn n)) atTop (𝓝 (edist x y)) := by
    simpa only [he, (C.isometry_embedding j ⟨t, htj⟩).edist_eq] using hxn.edist hyn
  have hb : ∀ᶠ n in atTop, metricVariance (ρn n : Measure (C.Space s)) (σn n) ≤
      edist (xn n) (yn n) ^ 2 + ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - (s : ℝ))) := by
    apply Eventually.of_forall
    intro n
    change metricVariance
      (((F (φ n)).kernel _ _ hst (xn n)).map (C.embedding (φ n) ⟨s, hs n⟩))
      (((F (φ n)).kernel _ _ hst (yn n)).map (C.embedding (φ n) ⟨s, hs n⟩)) ≤ _
    rw [metricVariance_map_isometry _ _ (C.isometry_embedding (φ n) ⟨s, hs n⟩)]
    exact hH n ⟨s, C.subset_domain (φ n) (hs n)⟩
      ⟨t, C.subset_domain (φ n) (ht n)⟩ hst (xn n) (yn n)
  have hvar := metricVariance_le_of_tendsto_bound hρ hσ
    ((ENNReal.Tendsto.pow (n := 2) hdxy).add_const _) hb
  change metricVariance
    (((F j).kernel _ _ hst x).map (C.embedding j ⟨s, hsj⟩))
    (((F j).kernel _ _ hst y).map (C.embedding j ⟨s, hsj⟩)) ≤ _ at hvar
  rwa [metricVariance_map_isometry _ _ (C.isometry_embedding j ⟨s, hsj⟩)] at hvar
end Bamler.MetricFlow.Correspondence
