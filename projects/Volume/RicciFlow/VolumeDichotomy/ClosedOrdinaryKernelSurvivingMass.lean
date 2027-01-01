/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedHeatTransportOnRegularHomotheties
import RicciFlow.VolumeDichotomy.ClosedOriginalLaterPoleRegularity

/-! # Ordinary heat mass on a pair of surviving regular chart domains -/
noncomputable section
open Set Function MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Integral.Measure Bamler Bamler.MetricFlow
open RicciFlow.Analysis.Heat.SmoothKernel Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : MeasurableSpace U := borel U
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : BorelSpace U := ⟨rfl⟩
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

set_option maxHeartbeats 800000 in
-- The actual transition measure is pulled back along two dependent embeddings.
/-- The native conjugate transition measure pulled back to an arbitrary open
part of a regular chart has the actual ordinary kernel density there. -/
theorem closedRegularChart_native_open_domain_kernel_density (A : F.RegularChart)
    (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t) {s : ℝ} (hs : s ∈ A.openTimes)
    (X : F.SpaceTime) (prior : s < X.time) (U : Opens A.Carrier) [SigmaCompactSpace U] :
    let e := A.slice ⟨s,hs.1⟩ ∘ (Subtype.val : U → A.Carrier)
    let k (y : U) := F.regularPartHeatKernel X (A.toSpaceTime (y.val,⟨s,hs.1⟩))
    let μ := F.kernel ⟨s,A.times_subset hs.1⟩ X.time prior.le X.point
    Continuous k ∧ MeasurableEmbedding e ∧ μ.comap e =
      (riemannianVolumeMeasure (𝓡 A.dim) U ((A.metric s).restrictOpen U)).withDensity
        (fun y => ENNReal.ofReal (k y)) := by
  intro e k μ
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let B := RegularChart.restrictOpen A U A.times Subset.rfl A.ordConnected_times
    (fun _ _ => self_mem_nhdsWithin)
  have hsB : s ∈ B.openTimes := hs
  have acc := isLeftAccumulationTime_of_leftOpen hI past (A.times_subset hs.1)
  have openE : Topology.IsOpenEmbedding e := (A.isOpenEmbedding_slice hs.1 acc).comp
    U.isOpen.isOpenEmbedding_subtypeVal
  have embedded : MeasurableEmbedding e := openE.measurableEmbedding
  have kt := B.mem_kernelTimes_of_mem_nhdsWithin hI hsB.2 (B.times_subset hsB.1) X.time.2 prior
  have cont : Continuous (B.kernelDensity X s) := B.continuous_kernelDensity X kt
  refine ⟨cont.congr (fun y => (regularPartHeatKernel_toSpaceTime_eq hI past B X hsB prior y).symm),
    embedded,?_⟩
  exact comap_kernel_eq_withDensity_regularPartHeatKernel hI past B X hsB prior

/-- A regular homothety and the two-point density scaling transport the actual
transition measures on their surviving domains. Their complementary masses are
equal even when both domains have positive missing mass. -/
theorem closedRegularChart_ordinary_kernel_surviving_mass (A : F.RegularChart)
    (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {s t : ℝ} (hs : s ∈ A.openTimes) (ht : t ∈ A.openTimes)
    (X Y : F.SpaceTime) (sx : s < X.time) (ty : t < Y.time)
    (U V : Opens A.Carrier) [SigmaCompactSpace U] [SigmaCompactSpace V]
    (D : U ≃ₘ⟮𝓡 A.dim, 𝓡 A.dim⟯ V) {c : ℝ} (hc : 0 < c)
    (metric : Diffeomorph.pullbackMetricCross ((A.metric t).restrictOpen V) D =
      scaleMetric (c ^ 2) (sq_pos_of_pos hc) ((A.metric s).restrictOpen U))
    (weight : ∀ x : U, F.regularPartHeatKernel X (A.toSpaceTime (x.val,⟨s,hs.1⟩)) =
      c^A.dim * F.regularPartHeatKernel Y (A.toSpaceTime ((D x).val,⟨t,ht.1⟩))) :
    let e := A.slice ⟨s,hs.1⟩ ∘ (Subtype.val : U → A.Carrier)
    let j := A.slice ⟨t,ht.1⟩ ∘ (Subtype.val : V → A.Carrier)
    let μ := F.kernel ⟨s,A.times_subset hs.1⟩ X.time sx.le X.point
    let ν := F.kernel ⟨t,A.times_subset ht.1⟩ Y.time ty.le Y.point
    (μ.comap e).map D = ν.comap j ∧ μ (range e)ᶜ = ν (range j)ᶜ := by
  intro e j μ ν
  let : BorelSpace U := ⟨rfl⟩
  let : BorelSpace V := ⟨rfl⟩
  let : IsProbabilityMeasure μ := (F.markov _ X.time sx.le).isProbabilityMeasure X.point
  let : IsProbabilityMeasure ν := (F.markov _ Y.time ty.le).isProbabilityMeasure Y.point
  obtain ⟨_,me,source⟩ := closedRegularChart_native_open_domain_kernel_density A hI past hs X sx U
  obtain ⟨cont,mj,target⟩ :=
    closedRegularChart_native_open_domain_kernel_density A hI past ht Y ty V
  have trans : (μ.comap e).map D = ν.comap j := by
    rw [source,target]
    exact map_weighted_volume_of_regular_homothety _ _ D hc metric _ _ cont.measurable weight
  refine ⟨trans,?_⟩
  have masses := congrArg (fun m : Measure V => m univ) trans
  rw [Measure.map_apply D.continuous.measurable MeasurableSet.univ,preimage_univ,
    me.comap_apply μ,mj.comap_apply ν,image_univ,image_univ] at masses
  rw [prob_compl_eq_one_sub me.measurableSet_range,prob_compl_eq_one_sub mj.measurableSet_range,
    masses]

end RicciFlow.VolumeDichotomy
