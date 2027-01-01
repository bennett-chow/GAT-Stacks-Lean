/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundPairSelfSimilarity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleWindowPropagation
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence

/-! # Scaling the actual pointed distance to the round flow at infinity -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u
variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t)
    (hI : Iic (t : ℝ) ⊆ I)

include hI in
/-- The common tangent window of an ancient past is the entire comparison slab. -/
private theorem window_eq_full (c : ℝ≥0) [NeZero c] (T : ℝ) :
    tangentWindow I t c T = Icc (-T) 0 :=
  tangentWindow_eq_Icc (fun _ hr => hI hr.2)

private theorem shift_comp_isometric (c a : ℝ≥0) [NeZero c] [NeZero a] :
    Nonempty (((F.rescaledPointedPair t x c).parabolicRescale a 0).AEIsometry
      (F.rescaledPointedPair t x (a*c))) := by
  have e := parabolicRescaleCompPairIsometry (F.pointedPastPair t x) c a (-((c:ℝ)^2*t)) 0
  have hτ : (a:ℝ)^2*(-((c:ℝ)^2*t))+0 = -(((a*c:ℝ≥0):ℝ)^2*t) := by
    rw [NNReal.coe_mul]
    ring
  change Nonempty (((F.rescaledPointedPair t x c).parabolicRescale a 0).AEIsometry
    ((F.pointedPastPair t x).parabolicRescale (a*c) (-(((a*c:ℝ≥0):ℝ)^2*t))))
  rw [← hτ]
  exact ⟨e⟩

include hI in
/-- Changing the original dilation and the comparison model together scales the
true pointed cost on the corresponding finite window by the length factor. -/
theorem tangentDistance_mul_of_rescaled_isometry {V W : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (c a : ℝ≥0) [NeZero c] [NeZero a] (e : (V.parabolicRescale a 0).AEIsometry W) (T : ℝ) :
    F.tangentDistance t x W (a*c) T = a * F.tangentDistance t x V c (T/(a:ℝ)^2) := by
  let L := Icc (-(T/(a:ℝ)^2)) (0:ℝ)
  let K := Icc (-T) (0:ℝ)
  let R := F.rescaledPointedPair t x c
  let U := F.rescaledPointedPair t x (a*c)
  have eqL := window_eq_full t hI c (T/(a:ℝ)^2)
  have eqK := window_eq_full t hI (a*c) T
  have hL := eqL ▸ tangentWindow_subset_domain I t c (T/(a:ℝ)^2)
  have hK := eqK ▸ tangentWindow_subset_domain I t (a*c) T
  have qL : L ⊆ Iic (0 : ℝ) := fun _ hr => hr.2
  have qK : K ⊆ Iic (0 : ℝ) := fun _ hr => hr.2
  have htime : parabolicTimes L a 0 = K := by
    ext r
    change ((r-0)/(a:ℝ)^2 ∈ L) ↔ r ∈ K
    change (-(T/(a:ℝ)^2) ≤ (r-0)/(a:ℝ)^2 ∧ (r-0)/(a:ℝ)^2 ≤ 0) ↔ -T ≤ r ∧ r ≤ 0
    rw [sub_zero,← neg_div,div_le_div_iff_of_pos_right (sq_scale_pos (c := a)),
      div_le_iff₀ (sq_scale_pos (c := a)),zero_mul]
  have hR := htime ▸ (parabolicTimes_mono (c := a) (t₀ := 0) hL)
  have hQ' := htime ▸ (parabolicTimes_mono (c := a) (t₀ := 0) qL)
  obtain ⟨j⟩ := shift_comp_isometric F t x c a
  have hnew := fDistance_restrict_congr_window U W (tangentWindow_subset_domain I t (a*c) T)
    (tangentWindow_subset_Iic I t (a*c) T) hK qK eqK ∅
  have hold := fDistance_restrict_congr_window R V
    (tangentWindow_subset_domain I t c (T/(a:ℝ)^2)) (tangentWindow_subset_Iic I t c (T/(a:ℝ)^2))
    hL qL eqL ∅
  change F.tangentDistance t x W (a*c) T = _ at hnew
  change F.tangentDistance t x V c (T/(a:ℝ)^2) = _ at hold
  rw [hnew,hold,← (j.onCommonWindow hR hK).fDistance_eq_left (empty_subset _) _,
    ← (e.onCommonWindow hQ' qK).fDistance_eq_right (empty_subset _) _,
    ← fDistance_restrict_congr_window (R.parabolicRescale a 0) (V.parabolicRescale a 0)
      (parabolicTimes_mono hL) (parabolicTimes_mono qL) hR hQ' htime ∅]
  exact fDistance_parabolicRescale a 0 (R.restrict hL) (V.restrict qL) ∅

include hI in
/-- With a measured round reference, changing the original blowdown dilation
has an exact cost on every window, even when the original flow is singular. -/
theorem tangentDistance_round_mul {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : IsRoundShrinkingCylinder Q) (c a : ℝ≥0) [NeZero c] [NeZero a] (T : ℝ) :
    F.tangentDistance t x Q (a*c) T =
      a * F.tangentDistance t x Q c (T/(a:ℝ)^2) := by
  obtain ⟨e⟩ := roundPair_rescaled_aeIsometry hQ hQ a
  exact tangentDistance_mul_of_rescaled_isometry F t x hI c a e T

end BryantBlueprint.SphericalEnd
