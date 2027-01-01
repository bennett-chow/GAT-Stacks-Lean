/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOrdinaryKernelSurvivingMass
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity

/-! # The distinguished measure on open domains of a native regular chart -/
noncomputable section
open Set Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : MeasurableSpace U := borel U
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : BorelSpace U := ⟨rfl⟩
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- Equality of the native chart densities and metric homothety identify the distinguished
measures on the two partial domains in both time directions. -/
theorem closedRegularChart_distinguished_partial_transport
    (m : F.ConjugateHeatFlow) (v : F.SpaceTime → ℝ) (density : IsChartDensity F m v)
    (A : F.RegularChart) (hI : I.OrdConnected) (past : ∀ r ∈ I, ∃ k ∈ I, k < r)
    {s t : ℝ} (hs : s ∈ A.openTimes) (ht : t ∈ A.openTimes)
    (U V : Opens A.Carrier) [SigmaCompactSpace U] [SigmaCompactSpace V]
    (D : U ≃ₘ⟮𝓡 A.dim, 𝓡 A.dim⟯ V) {c : ℝ} (hc : 0 < c)
    (metric : Diffeomorph.pullbackMetricCross ((A.metric t).restrictOpen V) D =
      scaleMetric (c ^ 2) (sq_pos_of_pos hc) ((A.metric s).restrictOpen U))
    (weight : ∀ x : U, v (A.toSpaceTime (x.val,⟨s,hs.1⟩)) =
      c^A.dim * v (A.toSpaceTime ((D x).val,⟨t,ht.1⟩))) :
    let e (x : U) := A.slice ⟨s,hs.1⟩ x.val
    let j (y : V) := A.slice ⟨t,ht.1⟩ y.val
    let μ : Measure _ := m.probability ⟨s,A.times_subset hs.1⟩
    let ν : Measure _ := m.probability ⟨t,A.times_subset ht.1⟩
    (μ.comap e).map D = ν.comap j ∧ (μ.comap e).map (j ∘ D) = ν.restrict (range j) ∧
      (ν.comap j).map (e ∘ D.symm) = μ.restrict (range e) := by
  intro e j μ ν
  let A₀ := RegularChart.restrictOpen A U A.times Subset.rfl A.ordConnected_times
    (fun _ _ => self_mem_nhdsWithin)
  let A₁ := RegularChart.restrictOpen A V A.times Subset.rfl A.ordConnected_times
    (fun _ _ => self_mem_nhdsWithin)
  have src := (density A₀ s hs).2
  have dst := density A₁ t ht
  have sourceDensity : μ.comap e =
      (riemannianVolumeMeasure (𝓡 A.dim) U ((A.metric s).restrictOpen U)).withDensity
        (fun x => ENNReal.ofReal (v (A.toSpaceTime (x.val,⟨s,hs.1⟩)))) := src
  have targetDensity : ν.comap j =
      (riemannianVolumeMeasure (𝓡 A.dim) V ((A.metric t).restrictOpen V)).withDensity
        (fun x => ENNReal.ofReal (v (A.toSpaceTime (x.val,⟨t,ht.1⟩)))) := dst.2
  have eq : (μ.comap e).map D = ν.comap j := by
    refine (congrArg (fun mass : Measure U => mass.map D) sourceDensity).trans
      (Eq.trans ?_ targetDensity.symm)
    have ct : Continuous (fun y : V => v (A.toSpaceTime (y.val,⟨t,ht.1⟩))) := dst.1
    exact map_weighted_volume_of_regular_homothety _ _ D hc metric _ _ ct.measurable weight
  have oe : Topology.IsOpenEmbedding e :=
    A₀.isOpenEmbedding_slice hs.1 (isLeftAccumulationTime_of_leftOpen hI past (A.times_subset hs.1))
  have oj : Topology.IsOpenEmbedding j :=
    A₁.isOpenEmbedding_slice ht.1 (isLeftAccumulationTime_of_leftOpen hI past (A.times_subset ht.1))
  have me : MeasurableEmbedding e := oe.measurableEmbedding (mα := borel U)
  have mj : MeasurableEmbedding j := oj.measurableEmbedding (mα := borel V)
  refine ⟨eq,?_,?_⟩
  · rw [← Measure.map_map mj.measurable D.continuous.measurable,eq,mj.map_comap]
  · rw [← eq,Measure.map_map (me.measurable.comp D.symm.continuous.measurable)
      D.continuous.measurable]
    have cancel : (e ∘ D.symm) ∘ D = e := funext fun x => congrArg e (D.symm_apply_apply x)
    rw [cancel, me.map_comap]

end RicciFlow.VolumeDichotomy
