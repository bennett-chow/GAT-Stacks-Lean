/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineDistanceAlongPair
import RicciFlow.VolumeDichotomy.WorldlineLocalNonexpansion

/-! # Nonexpansion along two actual existing worldlines

This is the complete common-interval distance argument. Its continuity comes
from transported compact balls and genuine first exit, not an assumed ordinary
flow. Both worldlines must still exist on the interval under consideration.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Geometry.RicciFlowSpacetime
open Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I)
  (hI : I.OrdConnected) (hIn : I.Nontrivial)
  (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)

/-- Distances cannot expand on a common compact interval of actual worldlines
when its genuine slices are complete and connected with nonnegative Ricci. -/
theorem worldline_pair_distance_nonincrease {t₀ t₁ a b : ℝ} (n : ℕ) [NeZero n]
    (p : SliceManifold F t₀ n) (q : SliceManifold F t₁ n) (hab : a ≤ b)
    (hwindow : Icc a b ⊆ interior I)
    (hp : Icc a b ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (p : F.regularPart))
    (hq : Icc a b ⊆ (F.regularPartSpacetime hI hIn hcompat).survivalTimes (q : F.regularPart))
    (hconnected : ∀ s ∈ Icc a b, ConnectedSpace (SliceManifold F s n))
    (hcomplete : ∀ s ∈ Icc a b, CompleteWorldlineSlice F hI hIn s n)
    (hRic : ∀ s ∈ I, ∀ y : SliceManifold F s n, ∀ v : TangentSpace (𝓡 n) y,
      0 ≤ ricciTensor (SliceManifold.metric F s n) y v v) :
    let S := F.regularPartSpacetime hI hIn hcompat
    (S.sliceEDist b (S.survivalPoint (p : F.regularPart) b)
      (S.survivalPoint (q : F.regularPart) b)).toReal ≤
    (S.sliceEDist a (S.survivalPoint (p : F.regularPart) a)
      (S.survivalPoint (q : F.regularPart) a)).toReal := by
  intro S
  apply worldline_distance_le_of_local_nonincrease hab
    (worldline_pair_distance_continuousOn F hI hIn hcompat n p q
      hwindow hp hq hconnected hcomplete)
  intro s hs
  have hscc := Ico_subset_Icc_self hs
  have hsi := hwindow hscc
  let := hconnected s hscc
  let := SliceManifold.sigmaCompactSpace (F := F) (t := s) (n := n) hI hIn
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (NeZero.ne n)⟩
  have hcs : RiemannianMetricComplete (SliceManifold.metric F s n) := hcomplete s hscc
  obtain ⟨p', hp'⟩ := SliceManifold.exists_survivalPoint_eq hI hIn hcompat p (hp hscc)
  obtain ⟨q', hq'⟩ := SliceManifold.exists_survivalPoint_eq hI hIn hcompat q (hq hscc)
  let d := riemannianEDistOf (SliceManifold.metric F s n) p' q'
  have hfin : d ≠ ⊤ := riemannianEDistOf_ne_top _ _ _
  let v : ℝ≥0 := ⟨d.toReal + 1, by positivity⟩
  let c : ℝ≥0 := 3 * v
  have hv : 0 < v := by change 0 < d.toReal + 1; positivity
  have hc : 0 < c := mul_pos (by norm_num) hv
  have hthird : c / 3 = v := mul_div_cancel_left₀ v (by norm_num)
  have hpx : riemannianEDistOf (SliceManifold.metric F s n) p' p' < (c/3 : ℝ≥0) := by
    rw [riemannianEDistOf_self,hthird]
    exact_mod_cast hv
  have hqy : d < (c/3 : ℝ≥0) := by
    rw [hthird, ← ENNReal.ofReal_toReal hfin]
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal d.toReal < ENNReal.ofReal (d.toReal + 1)
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  obtain ⟨ε,hε,hlocal⟩ := worldline_exists_local_nonexpansion F hI hIn hcompat hsi n hRic
    p' c hc (hcs.closedEBall_isCompact p' c) p' q' hpx hqy
  have hpn := worldline_survivalTimes_mem_nhdsWithin S (p : F.regularPart) (hp hscc)
  have hqn := worldline_survivalTimes_mem_nhdsWithin S (q : F.regularPart) (hq hscc)
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hsi)] at hpn hqn
  filter_upwards [Ioo_mem_nhdsGT (show s < s+ε by linarith),
    mem_nhdsWithin_of_mem_nhds hpn, mem_nhdsWithin_of_mem_nhds hqn]
    with r hr hpr hqr
  have hle := (hlocal r ⟨hr.1.le,hr.2.le⟩).2.2
  have hfinite : S.sliceEDist s (p' : F.regularPart) (q' : F.regularPart) ≠ ⊤ := by
    rw [SliceManifold.sliceEDist_eq_riemannianEDistOf hI hIn hcompat p' q']
    exact hfin
  have hre := ENNReal.toReal_mono hfinite hle
  rw [hp',hq',worldline_survivalPoint_compose (hp hscc) hpr,
    worldline_survivalPoint_compose (hq hscc) hqr] at hre
  exact hre

end RicciFlow.VolumeDichotomy
