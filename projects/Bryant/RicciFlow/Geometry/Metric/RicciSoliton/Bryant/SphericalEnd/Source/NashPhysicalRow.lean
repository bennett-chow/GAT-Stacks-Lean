/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartKernel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashTransfer
import RicciFlow.Bamler.Entropy.NashBasepoint

/-! # Recentered original physical rows in the support atlas

For any supported pole, its transition density on the strict past is the normalized
physical heat kernel. Its pointed Nash integral is the canonical closed-flow entropy.
-/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] borelOf borelSpace_borelOf
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- Intrinsic heat density on the supported flow equals the physical normalized kernel
at any moving pole and any strictly earlier point. -/
theorem regularPartHeatKernel_eq_physicalKernel (j : ℕ) (x : (B.supportedPair j).flow.SpaceTime)
    (s : physicalWindow j) (hsx : s < x.time) (y : (B.supportedPair j).flow.Slice s) :
    (B.supportedPair j).flow.regularPartHeatKernel x ⟨s,y⟩ =
      B.normalizedKernel j x.point.val x.time y.val s := by
  let φ := B.supportedPhysicalChart j
  have hs0 := lt_of_lt_of_le (show (s : ℝ) < x.time from hsx) x.time.2.2
  have ho : (s : ℝ) ∈ φ.openTimes :=
    ⟨⟨s.2, hs0⟩, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (isOpen_Iio.mem_nhds hs0))⟩
  let e : S.Space ≃ᵐ (B.supportedPair j).flow.Slice s :=
    { toFun := φ.slice ⟨s, ho.1⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := by
        apply ((B.measures j).restrictSupport_measurableEmbedding s).measurable_comp_iff.mp
        exact measurable_id
      measurable_invFun := ((B.measures j).restrictSupport_measurableEmbedding s).measurable }
  let hK := B.rescaled j s x.time hsx (ordConnected_Ioc.out s.2 x.time.2)
  have hc := (hK.smooth.contMDiff_spatial le_rfl hsx le_rfl).continuous
  apply Eq.symm
  apply eq_regularPartHeatKernel_of_comap_eq_withDensity ordConnected_Ioc
    (exists_earlier_source_time j) φ x ho hsx (hc.comp (continuous_const.prodMk continuous_id))
    (fun y => (hK.positive s x.time le_rfl hsx le_rfl x.point.val y).le) _ y.val
  refine (e.map_symm (μ := (B.supportedPair j).flow.kernel s x.time hsx.le x.point)).symm.trans ?_
  refine ((B.measures j).restrictSupport_map_kernel s x.time hsx.le x.point).trans ?_
  exact (B.flow_kernel j (v := s) (w := x.time) hsx.le x.point.val).trans
    (conjugateKernelMeasure_of_lt (B.originalSolution j).base.metric (B.normalizedKernel j) hsx
      (x.point.val : S.Space))

/-- In physical coordinates the intrinsic Perelman potential agrees with the
potential used in the original closed-flow estimates. -/
theorem perelmanPotential_eq_physicalKernelPotential (j : ℕ)
    (x : (B.supportedPair j).flow.SpaceTime) (s : physicalWindow j) (hsx : s < x.time)
    (y : (B.supportedPair j).flow.Slice s) :
    perelmanPotential 4 ((x.time : ℝ)-s)
      (fun z => (B.supportedPair j).flow.regularPartHeatKernel x ⟨s,z⟩) y =
    kernelPotential (B.originalSolution j).base.metric (B.normalizedKernel j) s x.time
      x.point.val y.val := by
  have hK : IsEvolvingHeatKernel (B.originalSolution j).base.metric s x.time
      (B.normalizedKernel j) :=
    B.rescaled j s x.time hsx (ordConnected_Ioc.out s.2 x.time.2)
  have hpos : 0 < B.normalizedKernel j x.point.val x.time y.val s :=
    hK.positive s x.time le_rfl hsx le_rfl x.point.val y.val
  rw [perelmanPotential, B.regularPartHeatKernel_eq_physicalKernel j x s hsx,
    Real.log_div hpos.ne' (prefactor_pos 4 (sub_pos.mpr hsx)).ne',
    log_prefactor _ (sub_pos.mpr hsx)]
  simp only [kernelPotential,finrank_euclideanSpace_fin,Nat.cast_ofNat]
  ring

/-- The pointed Nash integral built from the intrinsic support-flow density agrees
exactly with the original closed-flow pointed Nash entropy at the same gap. -/
theorem kernelNashIntegral_eq_physicalEntropy (j : ℕ) (x : (B.supportedPair j).flow.SpaceTime)
    (s : physicalWindow j) (hsx : s < x.time) :
    kernelNashIntegral (B.supportedPair j).flow 4 s x.time hsx x.point
      (fun y => (B.supportedPair j).flow.regularPartHeatKernel x ⟨s,y⟩) =
    pointedNashEntropy (B.originalSolution j).base.metric (B.normalizedKernel j) s x.time
      x.point.val := by
  let g := (B.originalSolution j).base.metric
  let K := B.normalizedKernel j
  have hK : IsEvolvingHeatKernel g s x.time K :=
    B.rescaled j s x.time hsx (ordConnected_Ioc.out s.2 x.time.2)
  let ρ := ((B.supportedPair j).flow.kernelProbability s x.time hsx.le x.point).toMeasure
  let w := kernelPotential g K s x.time x.point.val
  have hvol : ρ.map Subtype.val = conjugateKernelMeasure g K x.time x.point.val s :=
    ((B.measures j).restrictSupport_map_kernel s x.time hsx.le x.point).trans
      (B.flow_kernel j (v := s) (w := x.time) hsx.le x.point.val)
  have hsm := kernelPotential_contMDiff hK le_rfl hsx le_rfl x.point.val
  have hw : ∀ y : (B.supportedPair j).flow.Slice s,
      perelmanPotential 4 ((x.time : ℝ)-s)
        (fun z => (B.supportedPair j).flow.regularPartHeatKernel x ⟨s,z⟩) y = w y.val :=
    B.perelmanPotential_eq_physicalKernelPotential j x s hsx
  refine Eq.trans ?_ (pointedNashEntropy_eq_integral_potential hK le_rfl hsx le_rfl
    (x.point.val : S.Space)).symm
  unfold kernelNashIntegral
  simp_rw [hw]
  change (∫ y, w y.val ∂ρ) - _ = (∫ y, w y ∂conjugateKernelMeasure g K x.time x.point.val s) - _
  have he : Measurable (fun y : (B.supportedPair j).flow.Slice s => (y.val : S.Space)) :=
    ((B.measures j).restrictSupport_measurableEmbedding s).measurable
  have hcont : Continuous w := hsm.continuous
  have hmap := integral_map (μ := ρ) he.aemeasurable hcont.aestronglyMeasurable
  have hN : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  exact congrArg₂ (· - ·) ((hmap.symm).trans (congrArg (fun m => ∫ y, w y ∂m) hvol))
    (by simp [hN])

end BryantBlueprint.PhysicalSourceSlabs
