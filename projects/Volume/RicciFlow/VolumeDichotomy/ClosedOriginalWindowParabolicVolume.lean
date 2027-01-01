/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalRegularSliceVolume
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentBalls
import RicciFlow.VolumeDichotomy.PengLuInteriorCompactness
import RicciFlow.Bamler.MetricFlow.SupportParabolicNeighborhood
import RicciFlow.Bamler.MetricFlow.SmoothFlowTransport

/-! # Fourth-power ordinary volume bound on the actual source chart packings

Use the true transport ball centered at the given point of the restricted
support flow. Both tests of Wasserstein distance use the same earlier time.
The lower endpoint of the original closed slab is allowed. The comparison
window and the slice where volume is evaluated lie strictly in its interior.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlow Bamler.SmoothFlow RicciFlow.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Uniform physical volume on an original closed four-dimensional row,
including moving centers unrelated to its distinguished terminal pole. -/
theorem originalWindow_regular_sliceVolume_parabolicBall_le
    {h : ℝ} (hh : 0 ≤ h) (n : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : IsRicciFlowOn g (closedPoleSlab n h hh).carrier) (p : N)
    (hdim : Module.finrank ℝ E = 4)
    {W : Set ℝ} (hW : W ⊆ (closedPoleSlab n h hh).carrier)
    (ho : IsOpen W) (hc : W.OrdConnected) (hn : W.Nontrivial)
    (hleft : ∀ q : W, IsLeftAccumulationTime W q)
    (t : W) (ht : (t : ℝ) < h) (ha : -((n : ℝ) + 1) < (t : ℝ)) :
    let F := (closedPoleHeatPair hh n g hg p).flow.restrict hW
    ∀ compat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart,
      ∀ (q : F.SpaceTime) (r : ℝ≥0), 0 < r →
      ∀ hb : (q.time : ℝ) - (r^2 : ℝ≥0) ∈ W,
        -((n : ℝ) + 1) ≤ (q.time : ℝ) - 2 * (r : ℝ)^2 →
        (F.regularPartSpacetime hc hn compat).sliceVolume t
          (((↑) : F.regularPart → F.SpaceTime) ⁻¹' F.parabolicBall q r hb) ≤
            ENNReal.ofReal (closedPastCoarseVolumeConstant * (r : ℝ)^4) := by
  intro F compat q r hr hb hbuf
  let D := closedPoleSlab n h hh
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D := { base.metric := g }
  let a := -((n : ℝ) + 1)
  have halt : a < h := ha.trans ht
  have had : a ∈ D.carrier := left_mem_Icc.mpr halt.le
  have hhd : h ∈ D.carrier := right_mem_Icc.mpr halt.le
  let K := heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth a had h hhd halt.le
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn halt hg
  let p₀ : SlabPoint N a h := (q.point.val, ⟨q.time, hW q.time.2⟩)
  let T : Icc a h := ⟨t, hW t.2⟩
  let V : Set N := {y | (y, (t : ℝ)) ∈ kernelParabolicBall hK (p₀.1, (p₀.2 : ℝ)) r}
  apply le_trans (b := riemannianVolumeMeasure 𝓘(ℝ, E) N (g t) V)
  · apply originalWindow_regular_sliceVolume_le_ordinary hh n g hg p hW ho hc hn hleft t ht ha
    intro z hz hzt
    let q' : (closedPoleHeatPair hh n g hg p).flow.SpaceTime :=
      ⟨⟨q.time, hW q.time.2⟩, q.point⟩
    let z' : (closedPoleHeatPair hh n g hg p).flow.SpaceTime :=
      ⟨⟨z.val.time, hW z.val.time.2⟩, z.val.point⟩
    have hin : z' ∈ (closedPoleHeatPair hh n g hg p).flow.parabolicNeighborhood
        q' r (r^2) (r^2) (hW hb) := by
      obtain ⟨hbase, htop, cost⟩ := hz
      exact ⟨hbase, htop, cost⟩
    let G := evolvingMetricFlowOfSuperRicciFlowOn ordConnected_Icc
      (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
        hg.locallySmooth)
      (hg.isSuperRicciFlowOn.mono interior_subset)
    let μ := G.conjugateHeatKernelOfGreatest (isGreatest_Icc halt.le) p
    have hout := (MetricFlowPair.mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff μ
      q' z' r (r^2) (r^2) (hW hb)).mp hin
    let u : Icc a h := ⟨z.val.time, hW z.val.time.2⟩
    have hcost := (mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff
      ordConnected_Icc (metricFamilySmoothOn_of_forall_locallySmooth hg.locallySmooth)
      (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
        hg.locallySmooth)
      (hg.isSuperRicciFlowOn.mono interior_subset) halt.le had hhd p₀ (z.val.point.val, u)
      r (r^2) (r^2) (hW hb).1).mp hout
    have he := closedPast_ball_slice_eq_transport hK p₀ r u
    let y : N := z.val.point.val
    have htransport : (y, u) ∈ transportNeighborhood g K hK p₀ (r : ℝ)
        ((r : ℝ)^2) ((r : ℝ)^2) := by
      rwa [NNReal.coe_pow] at hcost
    have hphysical : (y, (u : ℝ)) ∈ kernelParabolicBall hK (p₀.1, (p₀.2 : ℝ)) r :=
      he.ge htransport
    change (y, (t : ℝ)) ∈ kernelParabolicBall hK (p₀.1, (p₀.2 : ℝ)) r
    exact (show (u : ℝ) = (t : ℝ) from hzt) ▸ hphysical
  · exact closedPast_ball_slice_volume_le hdim S hS hK
      (hg.locallySmooth a had h hhd halt.le) subset_rfl subset_rfl p₀ r hr hbuf T

end RicciFlow.VolumeDichotomy
