/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashPhysicalRow
import RicciFlow.Bamler.Entropy.PointedEnergyBounds
import RicciFlow.Bamler.Structure.OriginalTransportEntropy

/-! # Variance bounds for every recentered original physical row -/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Manifold DifferentialGeometry ProbabilityTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- Each recentered physical potential lies in L² for its own probability row. -/
theorem memLp_recentered_physical_potential (j : ℕ) (x : (B.supportedPair j).flow.SpaceTime)
    (s : physicalWindow j) (hsx : s < x.time) :
    MemLp (perelmanPotential 4 ((x.time : ℝ)-s)
      (fun y => (B.supportedPair j).flow.regularPartHeatKernel x ⟨s,y⟩)) 2
      ((B.supportedPair j).flow.kernel s x.time hsx.le x.point) := by
  let g := (B.originalSolution j).base.metric
  let K := B.normalizedKernel j
  let ρ := (B.supportedPair j).flow.kernel s x.time hsx.le x.point
  let w := kernelPotential g K s x.time (x.point.val : S.Space)
  have hK : IsEvolvingHeatKernel g s x.time K :=
    B.rescaled j s x.time hsx (ordConnected_Ioc.out s.2 x.time.2)
  have hc : Continuous w := (kernelPotential_contMDiff hK le_rfl hsx le_rfl x.point.val).continuous
  let : IsProbabilityMeasure
      (conjugateKernelMeasure (M := S.Space) g K x.time (x.point.val : S.Space) s) :=
    hK.isProbabilityMeasure_conjugate le_rfl hsx.le le_rfl (x.point.val : S.Space)
  have hw : MemLp w 2
      (conjugateKernelMeasure (M := S.Space) g K x.time (x.point.val : S.Space) s) :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : MeasurePreserving (fun y : (B.supportedPair j).flow.Slice s => (y.val : S.Space)) ρ
      (conjugateKernelMeasure (M := S.Space) g K x.time (x.point.val : S.Space) s) :=
    ⟨((B.measures j).restrictSupport_measurableEmbedding s).measurable,
      ((B.measures j).restrictSupport_map_kernel s x.time hsx.le x.point).trans
        (B.flow_kernel j (v := s) (w := x.time) hsx.le x.point.val)⟩
  exact (memLp_congr_ae (Eventually.of_forall
    (B.perelmanPotential_eq_physicalKernelPotential j x s hsx))).mpr (hw.comp_measurePreserving hm)

/-- One unit of available past before the fixed earlier time gives a variance bound
uniform over original flows and all later poles, using Bamler I, Proposition 5.3. -/
theorem variance_recentered_physical_potential_le (j : ℕ) (x : (B.supportedPair j).flow.SpaceTime)
    (s : physicalWindow j) (hsx : s < x.time) (hwait : (s : ℝ) - 1 ∈ physicalWindow j) :
    variance (perelmanPotential 4 ((x.time : ℝ)-s)
      (fun y => (B.supportedPair j).flow.regularPartHeatKernel x ⟨s,y⟩))
      ((B.supportedPair j).flow.kernel s x.time hsx.le x.point) ≤ 4-4*(s : ℝ) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let Sol := B.originalSolution j
  let g := Sol.base.metric
  let K := B.normalizedKernel j
  let a := (s : ℝ)-1
  have has : a < s := sub_lt_self _ zero_lt_one
  have hslab : Icc a (x.time : ℝ) ⊆ (originalInterval j).carrier :=
    ordConnected_Ioc.out hwait x.time.2
  have hflow := B.ricci j
  have hSol : IsSolutionOn Sol := hflow.isSolutionOn_of_ordConnected ordConnected_Ioc
    (has.trans hsx) hslab
  have hreg : Ioo a (x.time : ℝ) ⊆ (originalInterval j).regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans
      (interior_subset_regular j)
  have hK : IsEvolvingHeatKernel g a x.time K := B.rescaled j a x.time (has.trans hsx) hslab
  have hR (y : S.Space) : -2 ≤ metricScalarAt (g s) y := by
    have h := scalar_curvature_ge_neg_dim_div_two_time_of_complete Sol hSol has
      (fun z hz => hslab ⟨hz.1,hz.2.trans (show (s : ℝ) ≤ x.time from hsx.le)⟩)
      (fun z hz => hreg ⟨hz.1,hz.2.trans hsx⟩)
      (fun z _ => RiemannianMetricComplete.of_compact (g z)) y
    change -(Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) : ℝ) /
      (2*((s : ℝ)-a)) ≤ metricScalarAt (g s) y at h
    norm_num [a] at h
    exact h
  let w := kernelPotential g K s x.time (x.point.val : S.Space)
  let ρ := (B.supportedPair j).flow.kernel s x.time hsx.le x.point
  have he : Measurable (fun y : (B.supportedPair j).flow.Slice s => (y.val : S.Space)) :=
    ((B.measures j).restrictSupport_measurableEmbedding s).measurable
  have hvol : ρ.map Subtype.val =
      conjugateKernelMeasure (M := S.Space) g K x.time (x.point.val : S.Space) s :=
    ((B.measures j).restrictSupport_map_kernel s x.time hsx.le x.point).trans
      (B.flow_kernel j (v := s) (w := x.time) hsx.le x.point.val)
  have hc : Continuous w := (kernelPotential_contMDiff hK has.le hsx le_rfl x.point.val).continuous
  have hmap := variance_map (μ := ρ) hc.measurable.aemeasurable he.aemeasurable
  have hcmp := kernelPotential_variance_le Sol hSol hK
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab)
    has.le hsx le_rfl hreg hslab (by simp) x.point.val (-2) hR
  change variance w
    (conjugateKernelMeasure (M := S.Space) g K x.time (x.point.val : S.Space) s) ≤ _ at hcmp
  have hpot := funext (B.perelmanPotential_eq_physicalKernelPotential j x s hsx)
  change _ = w ∘ (fun y : (B.supportedPair j).flow.Slice s => (y.val : S.Space)) at hpot
  rw [hpot,← hmap]
  refine (congrArg (variance w) hvol).trans_le ?_
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp
  simp only [hn, Nat.cast_ofNat] at hcmp
  apply hcmp.trans
  have ht : (x.time : ℝ) ≤ 0 := x.time.2.2
  linarith only [ht]

end BryantBlueprint.PhysicalSourceSlabs
