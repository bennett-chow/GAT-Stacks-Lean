/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashWindowTransfer
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashFullMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashPhysicalVariance
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalEntropyThreshold
import RicciFlow.Bamler.Entropy.NashLowerTransport

/-! # One fixed original curvature scale from the limit's bounded potential tests

Once the intrinsic local Gaussian test lower bounds are available at a pole,
the radius atlas's full-kernel-measure property, the source kernel variance estimate,
Nash monotonicity, and recentered epsilon regularity give strictly positive radius.
-/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Manifold DifferentialGeometry ProbabilityTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal Manifold ContDiff
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)

/-- On any of the original closed flows an intrinsic earlier Nash integral is
bounded above by the physical closed entropy at any smaller positive time gap. -/
theorem intrinsicEarlierNash_le_physical_of_gap (j : ℕ) (x : (B.supportedPair j).flow.SpaceTime)
    (s : physicalWindow j) (hsx : s < x.time) {d : ℝ} (hd : 0 < d)
    (hgap : (s : ℝ) + d ≤ x.time) :
    intrinsicEarlierNash (B.supportedPair j).flow 4 x s hsx ≤
      pointedNashEntropy (B.originalSolution j).base.metric (B.normalizedKernel j)
        ((x.time : ℝ)-d) x.time x.point.val := by
  rw [intrinsicEarlierNash,B.kernelNashIntegral_eq_physicalEntropy]
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  let Sol := B.originalSolution j
  have hslab : Icc (s : ℝ) (x.time : ℝ) ⊆ (originalInterval j).carrier :=
    ordConnected_Ioc.out s.property x.time.property
  have hflow := B.ricci j
  have hsol : IsSolutionOn Sol := hflow.isSolutionOn_of_ordConnected ordConnected_Ioc hsx hslab
  have hreg : Ioo (s : ℝ) (x.time : ℝ) ⊆ (originalInterval j).regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans
      (interior_subset_regular j)
  have hh := pointedNashEntropy_antitoneOn_scale Sol hsol (B.rescaled j _ _ hsx hslab)
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab)
    le_rfl hreg hslab (by simp) (x.point.val : S.Space)
    (show d ∈ Ioc 0 ((x.time : ℝ)-s) from ⟨hd,by linarith⟩)
    (show (x.time : ℝ)-s ∈ Ioc 0 ((x.time : ℝ)-s) from ⟨sub_pos.mpr hsx,le_rfl⟩)
    (by linarith : d ≤ (x.time : ℝ)-s)
  simpa only [sub_sub_cancel,SolutionOn.family_metric] using hh

variable {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R' : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B' : PhysicalSourceSlabs R'}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B'.RadiusAtlas p)
local notation "P" => ofConjugateHeatFlowSupport μ

/-- A pair of calibrated bounded tests passing at every small past gap gives one
fixed radius with a strict lower bound on all sufficiently late actual recentered
closed-flow Nash entropies. The pole times and points can move. -/
theorem RadiusAtlas.exists_original_nash_scale_of_two_test_window
    (hD : D.HasFullKernelMeasure)
    (x : ∀ o, (B'.subsequencePairs D.index o).flow.SpaceTime) {J₀ : Set ℝ}
    (hx : D.terminalCorrespondence.PointConvergesWithin
      (fun o => (x o).time) (fun o => (x o).point) J₀) (hneg : ((x none).time : ℝ) < 0)
    {A B : BoundedPotentialTest} {q : ℝ}
    (hdet : DetectMeanBound.{u} A B (8 - 4 * ((x none).time : ℝ)) q)
    (hpass : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ hs : ((x none).time : ℝ)-τ ∈ (P).times, ∀ hτ : 0 < τ,
      let s : (P).times := ⟨((x none).time : ℝ)-τ,hs⟩
      let h : s < (x none).time := sub_lt_self _ hτ
      A.threshold < intrinsicEarlierTest (P).flow 4 (x none) s h A ∧
      B.threshold < intrinsicEarlierTest (P).flow 4 (x none) s h B) :
    ∃ r > (0 : ℝ), ∀ᶠ i in atTop, q-2 <
      pointedNashEntropy (B'.originalSolution (D.index i)).base.metric
        (B'.normalizedKernel (D.index i))
        (((x (some i)).time : ℝ) - r^2) (x (some i)).time (x (some i)).point.val := by
  let T : ℝ := (x none).time
  obtain ⟨δ,hδ,hsmall⟩ := (mem_nhdsGT_iff_exists_mem_Ioc_Ioo_subset zero_lt_one).mp hpass
  let lo := T-δ
  let hi := T-δ/2
  let d := δ/4
  have hd : 0 < d := div_pos hδ.1 (by norm_num)
  have hwin : lo < hi := by dsimp only [lo,hi]; linarith only [hδ.1]
  have hhi : hi+d ≤ T := by dsimp only [hi,d]; linarith only [hδ.1]
  have htime (s : ℝ) (hs : s ∈ Ioo lo hi) : s < T := hs.2.trans_le
    ((le_add_of_nonneg_right hd.le).trans hhi)
  refine ⟨Real.sqrt d,Real.sqrt_pos.mpr hd,?_⟩
  rw [Real.sq_sqrt hd.le]
  let N (i : ℕ) := pointedNashEntropy (B'.originalSolution (D.index i)).base.metric
    (B'.normalizedKernel (D.index i)) (((x (some i)).time : ℝ) - d)
      (x (some i)).time (x (some i)).point.val
  have hout := eventually_nash_gt_of_past_test_window D.setting x hx 4 D.chart hdet hwin hd.le
    hhi (fun s hs => ((htime s hs).trans hneg).le) N ?_ ?_ ?_ ?_
  · change ∀ᶠ i in atTop, q-(4:ℝ)/2 < N i at hout
    simpa only [show (4:ℝ)/2 = 2 by norm_num] using hout
  · filter_upwards [ae_restrict_of_ae (D.ae_positive_density_and_chart hD),
      ae_restrict_mem measurableSet_Ioo] with s hh hs
    intro hs' hlt
    have hτ : 0 < T-s := sub_pos.mpr (htime s hs)
    have hτ' : T-s < δ := by
      have := hs.1
      change T-δ < s at this
      linarith
    have hEq : ((x none).time : ℝ)-(T-s) = s := sub_sub_cancel T s
    have hsm := hsmall (show T-s ∈ Ioo 0 δ from ⟨hτ,hτ'⟩)
    have hsub := hsm (hEq.symm ▸ hs') hτ
    have hr : (⟨((x none).time : ℝ)-(T-s),hEq.symm ▸ hs'⟩ : (P).times) = ⟨s,hs'⟩ :=
      Subtype.ext hEq
    refine ⟨hh hs' ((htime s hs).trans hneg) (x none) hlt,?_⟩
    let Tests (r : (P).times) := ∀ h : r < (x none).time,
      A.threshold < intrinsicEarlierTest (P).flow 4 (x none) r h A ∧
      B.threshold < intrinsicEarlierTest (P).flow 4 (x none) r h B
    have htests : Tests ⟨((x none).time : ℝ)-(T-s),hEq.symm ▸ hs'⟩ := fun _ => hsub
    exact (hr ▸ htests : Tests ⟨s,hs'⟩) hlt
  · exact fun i s _ hsx => B'.memLp_recentered_physical_potential (D.index i) (x (some i)) s hsx
  · intro s hs
    have hwait := D.strictMono.tendsto_atTop.eventually
      (eventually_subset_physicalWindow (s-1) 0 (fun _ h => h.2))
    filter_upwards [hwait] with i hwait
    intro hs' hsx
    have h := B'.variance_recentered_physical_potential_le (D.index i) (x (some i))
      ⟨s,hs'⟩ hsx (hwait (left_mem_Icc.mpr (by linarith only [htime s hs,hneg])))
    apply h.trans
    have := hs.1
    change T-δ < s at this
    change 4-4*s ≤ 8-4*T
    linarith only [this,hδ.2]
  · intro s hs
    exact Eventually.of_forall fun i hs' hlt hgap =>
      B'.intrinsicEarlierNash_le_physical_of_gap (D.index i) (x (some i)) ⟨s,hs'⟩ hlt hd hgap.le

end BryantBlueprint.PhysicalSourceSlabs
