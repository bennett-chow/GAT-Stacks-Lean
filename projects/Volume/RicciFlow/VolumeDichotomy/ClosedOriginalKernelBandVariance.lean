/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.Bamler.Entropy.PointedEnergyBounds
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.Geometry.RicciFlowSolution

/-! # Uniform kernel-potential variance on the original closed time band -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On one tail of the original rows, all pole locations and all positive
time gaps on the fixed band share a variance bound. One extra unit of source
time supplies the scalar lower bound for the actual normalized potential. -/
theorem ClosedNoncollapsedLimitPresentation.original_band_kernel_potential_variance
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    {a : ℝ} (ha : a < h) :
    let n : ℝ := Module.finrank ℝ E
    ∀ᶠ i in atTop, ∀ (s t : ℝ), a ≤ s → s < t → t ≤ h → ∀ x : N,
      let g := P.metric i
      let K := heatKernelOverOfLocallySmooth g ordConnected_Icc (P.ricciFlow i).locallySmooth
      let μ := conjugateKernelMeasure g K t x s
      let f := kernelPotential g K s t x
      IsProbabilityMeasure μ ∧ MemLp f 2 μ ∧ ProbabilityTheory.variance f μ ≤ n * (1 + h-a) := by
  intro n
  let left := a-1
  have hleft : left < h := by dsimp only [left]; linarith
  have depth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [depth.eventually (eventually_ge_atTop (-left))] with i hi s t has hst hth x
  intro g K μ f
  let D := RealTimeInterval.closed left h hleft.le
  let S := toSolutionOn g D
  have sub : Icc left h ⊆ (closedPoleSlab (P.depth i) h hh).carrier :=
    fun q hq => ⟨by linarith [hq.1],hq.2⟩
  have hS : IsSolutionOn S := (P.ricciFlow i).isSolutionOn_closed hleft sub
  have hl := sub (left_mem_Icc.mpr hleft.le)
  have hr := sub (right_mem_Icc.mpr hleft.le)
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    (P.ricciFlow i).locallySmooth (c := left) hl h hr hleft.le
  have hp : left ≤ s := by dsimp only [left]; linarith
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate hp hst.le hth x
  have hR (y : N) : -n/2 ≤ metricScalarAt (g s) y := by
    have before : s-1 < s := by linarith
    have sub₀ : left ≤ s-1 := sub_le_sub_right has 1
    have u := scalar_lower_bound_from_earlier_slice S hS before
      (Icc_subset_Icc sub₀ (hst.le.trans hth)) (Ioo_subset_Ioo sub₀ (hst.le.trans hth)) y
    simpa only [n, SolutionOn.scalar, SolutionFamily.scalar, S, toSolutionOn,
      show s-(s-1) = 1 by ring, mul_one] using u.le
  refine ⟨inferInstance, ?_, ?_⟩
  · exact (kernelPotential_contMDiff hK hp hst hth x).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have v := kernelPotential_variance_le S hS hK
    ((P.ricciFlow i).locallySmooth left hl h hr hleft.le) hp hst hth
    (Ioo_subset_Ioo le_rfl hth) (Icc_subset_Icc le_rfl hth)
    (Nat.pos_of_ne_zero (NeZero.ne _)) x (-n/2) hR
  refine v.trans ?_
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have Δ : t - s ≤ h-a := sub_le_sub hth has
  calc
    n - 2 * (t-s) * (-n/2) = n * (1+(t-s)) := by ring
    _ ≤ n * (1+h-a) := mul_le_mul_of_nonneg_left (by linarith only [Δ]) hn

end RicciFlow.VolumeDichotomy
