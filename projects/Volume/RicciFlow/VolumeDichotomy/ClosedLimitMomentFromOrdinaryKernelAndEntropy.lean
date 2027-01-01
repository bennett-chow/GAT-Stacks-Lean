/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalMomentFromLimitKernelLower
import RicciFlow.VolumeDichotomy.ClosedChartDriftOnJointRetainedTimes
import RicciFlow.VolumeDichotomy.ClosedPhysicalTrajectoryDrift

/-! # Actual limit Dirac moments from the ordinary kernel and the original pointed entropy -/
noncomputable section
open Set Filter Function MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

set_option maxHeartbeats 1600000 in
-- The proof identifies native restricted and unrestricted row kernels at two chart points.
/-- One null set of times is chosen before every chart, pair of times, pole, and
test point. The bounding constant uses the lower ordinary limit kernel and the
physical pointed entropy on the prescribed rows. -/
theorem limit_moment_on_good_time_pairs_of_ordinary_kernel_lower
    (dim : 2 ≤ Module.finrank ℝ E)
    (complete : ∀ t, CompleteSpace (P.comparison.Space t))
    (sep : ∀ t, SeparableSpace (P.comparison.Space t))
    {a b : ℝ} (hb : b ≤ h)
    (htimes : ∀ o, (restrictFamily P.poleRows (Ioo a b) o).times = Ioo a b)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    let S (o : Option ℕ) := restrictFamily P.poleRows (Ioo a b) (o.map σ)
    let D := (restrictCorrespondence (P := P.poleRows) P.comparison (Ioo a b)).reindex
      (Option.map σ)
    let n := (Module.finrank ℝ E : ℝ)
    let Z := coarsePairGaussianCoefficient (Module.finrank ℝ E) (n/2)
    ∃ exc : Set ℝ, volume exc = 0 ∧ ∀ (A B : ConvergenceChart S D ∅),
      TimewiseTendsto A → TimewiseTendsto B → HeatKernelPairTendsto A B →
      ∀ (x : A.lim.Carrier) (y : B.lim.Carrier) {s t : ℝ} (st : s < t)
        (ht : t ∈ A.lim.times) (hs : s ∈ interior B.lim.times),
      s ∉ exc → t ∉ exc → ∀ C Y : ℝ,
      Real.exp (-C - n/2*Real.log (4*Real.pi*(t-s))) ≤ (S none).flow.regularPartHeatKernel
        (A.lim.toSpaceTime (x,⟨t,ht⟩)) (B.lim.toSpaceTime (y,⟨s,interior_subset hs⟩)) →
      (∀ᶠ i in atTop, ∀ hi : t ∈ (A.chart i).times,
        -Y ≤ pointedNashEntropy (P.metric (σ i)) (P.originalKernel (σ i)) s t
          (((A.chart i).slice ⟨t,hi⟩ (A.toCarrier i x)).val)) →
      (∫⁻ z, edist (B.lim.slice ⟨s,interior_subset hs⟩ y) z ∂(S none).flow.kernel _ _ st.le
        (A.lim.slice ⟨t,ht⟩ x)) ≤ ENNReal.ofReal (Real.sqrt (64 * max 0
          (Real.log Z + (C+1) + Y + n/2 + n * Real.log (4*Real.pi))) * Real.sqrt (t-s)) := by
  intro S D n Z
  have conv := originalPairWindow_converges (P := P.poleRows) (C := P.comparison)
    P.converges (Ioo a b)
  rw [empty_inter] at conv
  obtain ⟨κ,mono,exc,null,pass⟩ := closedChart_first_moments_on_conull_time_pairs
    (P := S) (C := D) (ordConnected_Iic.inter ordConnected_Ioo)
    (tangent_convergesWithinOnCompacts_comp_strictMono conv hσ)
    (fun t => complete ⟨t.val,t.property.1⟩) (fun t => sep ⟨t.val,t.property.1⟩)
  refine ⟨exc,null,?_⟩
  intro A B ta tb pair x y s t st ht hs sg tg C Y low floors
  have later := (htimes none).le (A.lim.times_subset ht)
  have earlier := (htimes none).le (B.lim.times_subset (interior_subset hs))
  have top (T : ℝ) (great : IsGreatest (Iic h ∩ Ioo a b) T) : t < T := by
    obtain ⟨v,tv,vb⟩ := exists_between later.2
    exact tv.trans_le (great.2 (show v ∈ Iic h ∩ Ioo a b from
      ⟨vb.le.trans hb,later.1.trans tv,vb⟩))
  apply pass B A tb ta s ⟨⟨(earlier.2.trans_le hb).le,earlier⟩,sg⟩
    t ⟨⟨(later.2.trans_le hb).le,later⟩,tg⟩ st.le top (interior_subset hs) ht y x
  have rows := P.original_row_moment_of_limit_kernel_lower dim hb htimes σ hσ A B pair x y
    st ht hs C Y low
  filter_upwards [mono.tendsto_atTop.eventually (rows.and floors)] with i hi hs' ht'
  obtain ⟨_,_,cap⟩ := hi.1
  exact (P.original_dirac_kernel_moment_eq_physical (σ (κ i)) _ _ st.le
    ((A.chart (κ i)).slice ⟨t,ht'⟩ (A.toCarrier (κ i) x))
    ((B.chart (κ i)).slice ⟨s,hs'⟩ (B.toCarrier (κ i) y))).le.trans (cap (hi.2 ht'))

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
