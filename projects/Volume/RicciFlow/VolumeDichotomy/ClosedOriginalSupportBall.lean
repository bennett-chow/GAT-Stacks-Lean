/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalWindowParabolicVolume

/-! # Original support balls are physical balls for the original kernels -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Forgetting the literal support subtype preserves membership in an
original P-star ball, with exactly the chosen original closed kernel. -/
theorem closed_original_support_ball_mem_kernelBall
    {h : ℝ} (hh : 0 ≤ h) (n : ℕ)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
    (q z : (closedPoleHeatPair hh n g hg p).flow.SpaceTime)
    (r : ℝ≥0)
    (hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (closedPoleHeatPair hh n g hg p).times)
    (hz : z ∈ (closedPoleHeatPair hh n g hg p).flow.parabolicBall q r hb) :
    let a := -((n : ℝ) + 1)
    let K := heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth
    ∀ hK : IsEvolvingHeatKernel g a h K,
      (z.point.val, (z.time : ℝ)) ∈ kernelParabolicBall hK (q.point.val, (q.time : ℝ)) r := by
  intro a K hK
  have hah : a < h := by dsimp only [a]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have had : a ∈ (closedPoleSlab n h hh).carrier := left_mem_Icc.mpr hah.le
  have hhd : h ∈ (closedPoleSlab n h hh).carrier := right_mem_Icc.mpr hah.le
  let G := evolvingMetricFlowOfSuperRicciFlowOn ordConnected_Icc
    (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
      hg.locallySmooth) (hg.isSuperRicciFlowOn.mono interior_subset)
  let μ := G.conjugateHeatKernelOfGreatest (isGreatest_Icc hah.le) p
  have hout := (MetricFlowPair.mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff μ
    q z r (r^2) (r^2) hb).mp hz
  let p₀ : SlabPoint N a h := (q.point.val, q.time)
  let u : Icc a h := z.time
  have hcost := (mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
    ordConnected_Icc (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
      hg.locallySmooth) (hg.isSuperRicciFlowOn.mono interior_subset)
    hah.le had hhd p₀ (z.point.val, u) r (r^2) (r^2) hb.1).mp hout
  have he := closedPast_ball_slice_eq_transport hK p₀ r u
  let y : N := z.point.val
  have htransport : (y, u) ∈ transportNeighborhood g K hK p₀ (r : ℝ)
      ((r : ℝ)^2) ((r : ℝ)^2) := by
    rwa [NNReal.coe_pow] at hcost
  exact he.ge htransport
end RicciFlow.VolumeDichotomy
