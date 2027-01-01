/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCorrespondence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashClosedSupport
import RicciFlow.Bamler.Entropy.PointedEnergyBounds
import RicciFlow.Bamler.Structure.OriginalTransportEntropy
import RicciFlow.Bamler.Entropy.NashDoubling

/-! # Native Nash comparisons on the original first-blowup slabs

Bamler I, Proposition 5.3 bounds the centered variance on every admitted slice
with a unit of earlier existence. Hamilton’s scalar maximum principle supplies the
required lower scalar bound uniformly in all stages and all recentered poles. -/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Manifold DifferentialGeometry ProbabilityTheory
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
  {K : ℕ → KernelFunction S.Space}
  (hKr : ∀ n, IsEvolvingHeatKernelOn (B.metric n) (Ioc a b) (B.normalizedKernel n (K n)))
local notation "Q" j => ofConjugateHeatFlowSupport (B.measure hKr j)

private theorem earlier_time (s : ℝ) (hs : s ∈ Ioc a b) : ∃ r ∈ Ioc a b, r < s := by
  obtain ⟨r,har,hrs⟩ := exists_between hs.1
  exact ⟨r,⟨har,hrs.le.trans hs.2⟩,hrs⟩

/-- Each intrinsic earlier potential is genuinely square integrable under its
own recentered support row. -/
theorem memLp_intrinsic_potential (j : ℕ) (x : (Q j).flow.SpaceTime) (s : Ioc a b)
    (hsx : s < x.time) :
    MemLp (intrinsicEarlierPotential (Q j).flow 4 x s) 2
      ((Q j).flow.kernel s x.time hsx.le x.point) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  exact ClosedKernelSupport.memLp_intrinsic_potential ordConnected_Ioc earlier_time
    (B.ricci j) (hKr j) B.greatest (B.physicalPole j) x s hsx

/-- The actual support-flow Nash integral equals the pointed Nash entropy of the
same original closed Ricci-flow kernel and pole. -/
theorem intrinsic_nash_eq_original (j : ℕ) (x : (Q j).flow.SpaceTime) (s : Ioc a b)
    (hsx : s < x.time) :
    intrinsicEarlierNash (Q j).flow 4 x s hsx = pointedNashEntropy (B.metric j)
      (B.normalizedKernel j (K j)) s x.time x.point.val := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  exact ClosedKernelSupport.intrinsic_nash_eq ordConnected_Ioc earlier_time
    (B.ricci j) (hKr j) B.greatest (B.physicalPole j) x s hsx

/-- The centered support-flow potential variance has a stage-independent bound
once one unit of earlier existence is available. -/
theorem variance_intrinsic_potential_le_wait (j : ℕ) (x : (Q j).flow.SpaceTime)
    (s : Ioc a b) (hsx : s < x.time) (hwait : (s : ℝ) - 1 ∈ Ioc a b) :
    variance (intrinsicEarlierPotential (Q j).flow 4 x s)
      ((Q j).flow.kernel s x.time hsx.le x.point) ≤ 4 + 4 * (b - (s : ℝ)) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  apply (ClosedKernelSupport.intrinsic_variance_eq ordConnected_Ioc earlier_time
    (B.ricci j) (hKr j) B.greatest (B.physicalPole j) x s hsx).trans_le
  let r := (s : ℝ)-1
  have hrs : r < s := sub_lt_self _ zero_lt_one
  have hslab : Icc r (x.time : ℝ) ⊆ B.interval.carrier := ordConnected_Ioc.out hwait x.time.2
  have hflow := B.ricci j
  have hSol : IsSolutionOn (B.solution j) := hflow.isSolutionOn_of_ordConnected
    ordConnected_Ioc (hrs.trans hsx) hslab
  have hreg : Ioo r (x.time : ℝ) ⊆ B.interval.regular := by
    have hr := (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)
    change Ioo r (x.time : ℝ) ⊆ Ioo a b
    exact hr.trans (by change interior (Ioc a b) ⊆ Ioo a b; rw [interior_Ioc])
  have hK := hKr j r x.time (hrs.trans hsx) hslab
  have hR (y : S.Space) : -2 ≤ metricScalarAt (B.metric j s) y := by
    have h := scalar_curvature_ge_neg_dim_div_two_time_of_complete (B.solution j) hSol hrs
      (fun z hz => hslab ⟨hz.1,hz.2.trans (show (s : ℝ) ≤ x.time from hsx.le)⟩)
      (fun z hz => hreg ⟨hz.1,hz.2.trans hsx⟩)
      (fun z _ => RiemannianMetricComplete.of_compact (B.metric j z)) y
    change -(Module.finrank ℝ (Euc 4) : ℝ)/(2*((s : ℝ)-r)) ≤ metricScalarAt (B.metric j s) y at h
    norm_num [r,Euc] at h
    exact h
  have hcmp := kernelPotential_variance_le (B.solution j) hSol hK
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab)
    hrs.le hsx le_rfl hreg hslab (by simp) (x.point.val : S.Space) (-2) hR
  apply hcmp.trans
  simp only [finrank_euclideanSpace_fin,Nat.cast_ofNat]
  have hxb : (x.time : ℝ) ≤ b := x.time.2.2
  linarith only [hxb]

/-- Physical Nash monotonicity from the retained earlier slice to a predetermined
smaller positive gap. Both sides use the original moving pole. -/
theorem intrinsic_nash_le_original_of_gap (j : ℕ) (x : (Q j).flow.SpaceTime)
    (s : Ioc a b) (hsx : s < x.time) {d : ℝ} (hd : 0 < d) (hgap : (s : ℝ) + d ≤ x.time) :
    intrinsicEarlierNash (Q j).flow 4 x s hsx ≤ pointedNashEntropy (B.metric j)
      (B.normalizedKernel j (K j)) ((x.time : ℝ)-d) x.time x.point.val := by
  rw [B.intrinsic_nash_eq_original hKr j x s hsx]
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  have hslab : Icc (s : ℝ) (x.time : ℝ) ⊆ B.interval.carrier := ordConnected_Ioc.out s.2 x.time.2
  have hflow := B.ricci j
  have hSol : IsSolutionOn (B.solution j) :=
    hflow.isSolutionOn_of_ordConnected ordConnected_Ioc hsx hslab
  have hreg : Ioo (s : ℝ) (x.time : ℝ) ⊆ B.interval.regular := by
    have hr := (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)
    change Ioo (s : ℝ) (x.time : ℝ) ⊆ Ioo a b
    exact hr.trans (by change interior (Ioc a b) ⊆ Ioo a b; rw [interior_Ioc])
  have hh := pointedNashEntropy_antitoneOn_scale (B.solution j) hSol (hKr j _ _ hsx hslab)
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hslab)
    le_rfl hreg hslab (by simp) (x.point.val : S.Space)
    (show d ∈ Ioc 0 ((x.time : ℝ)-s) from ⟨hd,by linarith⟩)
    (show (x.time : ℝ)-s ∈ Ioc 0 ((x.time : ℝ)-s) from ⟨sub_pos.mpr hsx,le_rfl⟩)
    (by linarith : d ≤ (x.time : ℝ)-s)
  simp only [sub_sub_cancel,SolutionOn.family_metric] at hh
  exact hh

end BryantBlueprint.FirstBlowupSlab
