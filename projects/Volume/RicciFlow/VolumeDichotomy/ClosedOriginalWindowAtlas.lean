/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAtlasWindow
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas

/-! # One comparison atlas on an open window of the original sequence

The countable native atlas covers every point of smooth convergence on the
window. Its members use a single subsequence and retain chart transitions
and the two-point heat kernels of these same rows.
-/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry
open Bamler.SmoothFlow
open scoped Topology NNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every point of the original smooth convergence locus lies at an
interior chart time in one common countable atlas. The global identification
of the intrinsic regular part with this locus is a separate geometric step. -/
theorem exists_common_atlas_on_original_window (full : Q.times = Iic h)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    {a b : ℝ} (hab : a < b) (hbh : b ≤ h) :
    ∃ s : ℕ → ℕ, ∃ hs : StrictMono s,
      let D := P.subsequence s hs.tendsto_atTop
      let pairs := restrictFamily D.poleRows (Ioo a b)
      let C := restrictCorrespondence (P := D.poleRows) D.comparison (Ioo a b)
      (∀ o, (pairs o).times = Ioo a b) ∧
      ∃ (hI : ∀ o, (pairs o).times.OrdConnected) (hIn : ∀ o, (pairs o).times.Nontrivial)
        (hc : RegularPartsCompatible pairs) (σ : ℕ → ℕ), StrictMono σ ∧
        ∃ (ι : Type) (_ : Countable ι) (K : ι → ConvergenceChart (fun o => pairs (o.map σ))
          (C.reindex (Option.map σ)) ∅),
          (∀ w ∈ smoothSet C ∅ hI hIn hc, ∃ i, ∃ y : (K i).lim.Carrier,
            ∃ ht : (w.time : ℝ) ∈ interior (K i).lim.times,
              (K i).lim.toSpaceTime (y, ⟨_, interior_subset ht⟩) = w) ∧
          (∀ i j, TransitionsTendstoId (K i) (K j)) ∧
          (∀ i j, HeatKernelPairTendsto (K i) (K j)) ∧ (∀ i, TimewiseTendsto (K i)) := by
  obtain ⟨s, hs, hS, htimes⟩ := P.exists_original_open_window_setting full hH hab hbh
  refine ⟨s, hs, ?_⟩
  let D := P.subsequence s hs.tendsto_atTop
  let pairs := restrictFamily D.poleRows (Ioo a b)
  let C := restrictCorrespondence (P := D.poleRows) D.comparison (Ioo a b)
  have hI := hS.ordConnected_times
  have hIn (o : Option ℕ) : (pairs o).times.Nontrivial := by
    rw [htimes]
    exact (Ioo_infinite hab).nontrivial
  let hc := hS.regularPartsCompatible'
  obtain ⟨σ, hσ, ι, hι, K, hcov, _, htrans, hkernel, htime, hopen⟩ :=
    thm921_atlas_of_setting_isOpen hS hI hIn hc id strictMono_id
  refine ⟨htimes, hI, hIn, hc, σ, hσ, ι, hι, K, ?_, htrans, hkernel, htime⟩
  intro w hw
  have ht : (w.time : ℝ) ∈ Ioo a b := (htimes none).le w.time.2
  obtain ⟨r, hwr, hrb⟩ := exists_between ht.2
  have inAtlas : w ∈ ⋃ i, range (K i).lim.toSpaceTime := by
    rw [hcov]
    exact ⟨hw, r, ⟨hrb.le.trans hbh, ht.1.trans hwr, hrb⟩, hwr⟩
  obtain ⟨i, ⟨⟨y, t⟩, he⟩⟩ := mem_iUnion.mp inAtlas
  have sameTime : (t : ℝ) = w.time :=
    congrArg (fun q : (pairs none).flow.SpaceTime => (q.time : ℝ)) he
  have member : (w.time : ℝ) ∈ (K i).lim.times := by rw [← sameTime]; exact t.2
  refine ⟨i, y, (hopen i).interior_eq.symm ▸ member, ?_⟩
  have et : (⟨(w.time : ℝ), member⟩ : (K i).lim.times) = t := Subtype.ext sameTime.symm
  exact (congrArg (fun v => (K i).lim.toSpaceTime (y, v)) et).trans he

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
