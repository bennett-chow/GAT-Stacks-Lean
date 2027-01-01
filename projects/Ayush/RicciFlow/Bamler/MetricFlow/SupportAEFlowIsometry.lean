/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportTimeRestriction
import RicciFlow.Bamler.MetricFlow.SupportFlowIsometry
import RicciFlow.Bamler.MetricFlow.AEFlowIsometry

/-!
# Support restriction of almost-everywhere flow isometries

For interval time domains, deleting a null set preserves intrinsic support at
every retained time. Thus an almost-everywhere flow isometry restricts to the
actual support flows on exactly its original common time domain. The given
ambient slice maps and kernel equations are retained, including in extinction
and degenerate interval cases.
-/

open MeasureTheory Set

universe u

namespace Bamler.MetricFlow

private theorem future_interpolation_of_null_diff {I J : Set ℝ}
    (hJI : J ⊆ I) (hI : OrdConnected I) (hnull : volume (I \ J) = 0)
    (s : J) (t : I) (hst : (s : ℝ) < t) :
    ∃ r : J, s < r ∧ (r : ℝ) ≤ t := by
  classical
  by_contra h
  have hsub : Ioo (s : ℝ) (t : ℝ) ⊆ I \ J := by
    intro r hr
    refine ⟨hI.out (hJI s.property) t.property ⟨hr.1.le, hr.2.le⟩, ?_⟩
    intro hrJ
    exact h ⟨⟨r, hrJ⟩, hr.1, hr.2.le⟩
  exact (ne_of_gt ((Measure.measure_Ioo_pos volume).mpr hst))
    (measure_mono_null hsub hnull)

/-- On an interval time domain, deleting a null set commutes with taking
intrinsic support, via the identity on ambient points. -/
noncomputable def supportFlowRestrictIsometryOfNullDiff {I J : Set ℝ}
    (F : MetricFlow.{u} I) (hJI : J ⊆ I) (hI : OrdConnected I)
    (hnull : volume (I \ J) = 0) :
    FlowIsometry (F.supportFlow.restrict hJI) (F.restrict hJI).supportFlow :=
  F.supportFlowRestrictIsometryOfFutureInterpolation hJI
    (future_interpolation_of_null_diff hJI hI hnull)

namespace AEFlowIsometry

variable {I J : Set ℝ} {F : MetricFlow.{u} I} {G : MetricFlow.{u} J}

/-- An almost-everywhere flow isometry between interval-time flows induces one
between their intrinsic-support flows on the same common times. -/
noncomputable def supportFlow (e : AEFlowIsometry F G)
    (hI : OrdConnected I) (hJ : OrdConnected J) :
    AEFlowIsometry F.supportFlow G.supportFlow where
  times := e.times
  subset_left := e.subset_left
  subset_right := e.subset_right
  null_left := e.null_left
  null_right := e.null_right
  iso := ((F.supportFlowRestrictIsometryOfNullDiff e.subset_left hI e.null_left).trans
    e.iso.supportFlow).trans
      (G.supportFlowRestrictIsometryOfNullDiff e.subset_right hJ e.null_right).symm

/-- The support construction keeps the exact original common time domain. -/
theorem supportFlow_times (e : AEFlowIsometry F G)
    (hI : OrdConnected I) (hJ : OrdConnected J) :
    (e.supportFlow hI hJ).times = e.times := rfl

/-- The induced map on support points is the original ambient slice map. -/
theorem supportFlow_slice_coe (e : AEFlowIsometry F G)
    (hI : OrdConnected I) (hJ : OrdConnected J) (t : e.times)
    (x : (F.supportFlow.restrict e.subset_left).Slice t) :
    ((e.supportFlow hI hJ).iso.slice t x).val = e.iso.slice t x.val := rfl

/-- Taking support preserves inversion on the same almost-everywhere domain. -/
theorem supportFlow_symm (e : AEFlowIsometry F G)
    (hI : OrdConnected I) (hJ : OrdConnected J) :
    e.symm.supportFlow hJ hI = (e.supportFlow hI hJ).symm := by
  cases e
  congr 1

/-- Taking support preserves the identity almost-everywhere flow isometry. -/
theorem supportFlow_refl (F : MetricFlow.{u} I) (hI : OrdConnected I) :
    (refl F).supportFlow hI hI = refl F.supportFlow := by
  congr 1

/-- Taking support preserves composition, on the original intersection of the
common time domains. -/
theorem supportFlow_trans {K : Set ℝ} {H : MetricFlow.{u} K}
    (e : AEFlowIsometry F G) (f : AEFlowIsometry G H)
    (hI : OrdConnected I) (hJ : OrdConnected J) (hK : OrdConnected K) :
    (e.trans f).supportFlow hI hK = (e.supportFlow hI hJ).trans (f.supportFlow hJ hK) := by
  cases e
  cases f
  congr 1

end AEFlowIsometry

end Bamler.MetricFlow
