/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SupportedSolitonDefect
import RicciFlow.Bamler.MetricFlow.SupportAmbientRegularChart
import RicciFlow.Bamler.MetricFlow.ConvergenceChartDensity

/-! # The canonical nonterminal chart density on the original physical flow

The physical identity chart and the supported source give two descriptions of the
same conjugate measure. Continuity of both densities and full support of its
Riemannian volume identify them everywhere at every strictly past time.
-/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology ENNReal Manifold ContDiff
namespace BryantBlueprint.PhysicalSourceSlabs
universe u
attribute [local instance] borelOf borelSpace_borelOf
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- The entire original smooth manifold embedded as the strict-past chart in
the supported canonical physical source. -/
def supportedPhysicalChart (j : ℕ) : (B.supportedPair j).flow.RegularChart := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  exact SmoothFlow.ricciFlowHeatKernelSupportRegularChart ordConnected_Ioc
    (exists_earlier_source_time j) (B.ricci j) (B.rescaled j) (greatest j)
    ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j)))

/-- In the original smooth chart the comap of the distinguished probability
equals the physical kernel times the actual Riemannian volume. -/
theorem comap_physicalChart_eq (j : ℕ) {t : ℝ} (ht : t ∈ physicalWindow j) (ht₀ : t < 0) :
    let φ := B.supportedPhysicalChart j
    let τ : φ.times := ⟨t, ht, ht₀⟩
    (((B.supportedPair j).conjugate.probability ⟨t, ht⟩).toMeasure.comap (φ.slice τ)) =
      (sliceVolume (R.physicalMetricFamily (B.index j)) t).withDensity
        fun y => ENNReal.ofReal (B.normalizedKernel j
          ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j)))
            0 y t) := by
  let φ := B.supportedPhysicalChart j
  let τ : φ.times := ⟨t, ht, ht₀⟩
  let ν := ((B.supportedPair j).conjugate.probability ⟨t, ht⟩).toMeasure
  let e : S.Space ≃ᵐ (B.supportedPair j).flow.Slice ⟨t, ht⟩ :=
    { toFun := φ.slice τ
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := by
        apply ((B.measures j).restrictSupport_measurableEmbedding ⟨t, ht⟩).measurable_comp_iff.mp
        exact measurable_id
      measurable_invFun := ((B.measures j).restrictSupport_measurableEmbedding ⟨t, ht⟩).measurable }
  let p := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  refine (e.map_symm (μ := ν)).symm.trans ?_
  refine (MetricFlowPair.ofConjugateHeatFlowSupport_map_probability (B.measures j) ⟨t, ht⟩).trans ?_
  refine ((B.flow j).conjugateHeatKernelOfGreatest_probability (greatest j) p ⟨t, ht⟩).trans ?_
  exact (B.flow_kernel j (v := ⟨t, ht⟩) (w := ⟨0,(greatest j).1⟩) ht.2 p).trans
    (conjugateKernelMeasure_of_lt _ _ ht₀ p)

/-- At each strictly past point the canonical nonterminal density in Bamler II
equals the genuine normalized heat kernel in the original manifold coordinates. -/
theorem nonterminalDensity_eq_physicalKernel (j : ℕ) {t : ℝ} (ht : t ∈ physicalWindow j)
    (ht₀ : t < 0) (x : (B.supportedPair j).flow.Slice ⟨t, ht⟩) :
    nonterminalDensity ordConnected_Ioc (B.supportedPair j).conjugate ⟨⟨t, ht⟩, x⟩ =
      B.normalizedKernel j
        ((S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j)))
          0 x.val t := by
  let φ := B.supportedPhysicalChart j
  let μ := (B.supportedPair j).conjugate
  let p := (S.coords (R.physicalPoleTime (B.index j))).symm (R.physicalPole (B.index j))
  have ho : t ∈ φ.openTimes :=
    ⟨⟨ht, ht₀⟩, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (isOpen_Iio.mem_nhds ht₀))⟩
  have hm : ¬ IsGreatest (physicalWindow j) t := fun h => ht₀.not_ge (h.2 (greatest j).1)
  have hI : Icc t 0 ⊆ physicalWindow j := ordConnected_Ioc.out ht (greatest j).1
  have hK := B.rescaled j t 0 ht₀ hI
  have hc := (hK.smooth.contMDiff_spatial le_rfl ht₀ le_rfl).continuous
  exact RegularChart.density_eq_of_slice_eq_of_sigmaCompact φ φ ho.1 ho.1 _
    (continuous_nonterminalDensity ordConnected_Ioc μ φ ho hm)
    (hc.comp (continuous_const.prodMk continuous_id))
    (fun _ => nonterminalDensity_nonneg ordConnected_Ioc μ _)
    (fun y => (hK.positive t 0 le_rfl ht₀ le_rfl p y).le)
    (comap_eq_withDensity_nonterminalDensity ordConnected_Ioc μ φ ho hm)
    (B.comap_physicalChart_eq j ht ht₀) (p := x.val) (q := x.val) rfl

end BryantBlueprint.PhysicalSourceSlabs
