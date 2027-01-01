/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledPairComposition
import RicciFlow.Bamler.MetricFlow.TangentFlowLimit
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence

/-! # Window distances between actual and limiting pointed flows -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u
private abbrev pastSubset (T : ℝ) : Icc (-T) (0:ℝ) ⊆ Iic (0:ℝ) := fun _ ht => ht.2

/-- The intrinsic measured flow distance on the closed comparison window. -/
def modelWindowDistance (P Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (T : ℝ) : ℝ≥0∞ :=
  fDistance (P.restrict (pastSubset T)) (Q.restrict (pastSubset T)) ∅

theorem modelWindowDistance_mono (P Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    {S T : ℝ} (hST : S ≤ T) : modelWindowDistance P Q S ≤ modelWindowDistance P Q T := by
  simpa only [empty_inter,modelWindowDistance] using fDistance_restrict_le_of_subset P Q
    (pastSubset T) (pastSubset T) (Icc_subset_Icc_left (neg_le_neg hST)) measurableSet_Icc ∅

variable {I : Set ℝ} (F : MetricFlow.{u} I) (t : I) (x : F.Slice t) (hI : Iic (t : ℝ) ⊆ I)
  (P Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (c : ℝ≥0) [NeZero c]

include hI in
private theorem fullWindowDomain (T : ℝ) : Icc (-T) 0 ⊆
    parabolicTimes (I ∩ Iic (t : ℝ)) c (-((c:ℝ)^2*t)) :=
  Icc_subset_shiftTimes T (fun _ hs => ⟨hI hs.2,hs.2⟩)

include hI in
theorem tangentDistance_eq_commonWindow (T : ℝ) :
    F.tangentDistance t x P c T = fDistance ((F.rescaledPointedPair t x c).restrict
      (fullWindowDomain t hI c T)) (P.restrict (pastSubset T)) ∅ :=
  fDistance_restrict_congr_window _ _ _ _ _ _ (tangentWindow_eq_Icc (fun _ hs => hI hs.2)) ∅

include hI in
theorem tangentDistance_mono_depth {S T : ℝ} (hST : S ≤ T) :
    F.tangentDistance t x P c S ≤ F.tangentDistance t x P c T := by
  rw [tangentDistance_eq_commonWindow F t x hI,tangentDistance_eq_commonWindow F t x hI]
  simpa only [empty_inter] using fDistance_restrict_le_of_subset (F.rescaledPointedPair t x c) P
    (fullWindowDomain t hI c T) (pastSubset T)
    (Icc_subset_Icc_left (neg_le_neg hST)) measurableSet_Icc ∅

include hI in
theorem modelWindowDistance_le_via_blowdown (T : ℝ) :
    modelWindowDistance P Q T ≤ F.tangentDistance t x P c T + F.tangentDistance t x Q c T := by
  rw [tangentDistance_eq_commonWindow F t x hI,tangentDistance_eq_commonWindow F t x hI,
    fDistance_comm ((F.rescaledPointedPair t x c).restrict _) (P.restrict _) ∅]
  exact fDistance_triangle _ _ _ ∅

theorem tangentDistance_eq_of_measured_isometry (e : P.AEIsometry Q) (T : ℝ) :
    F.tangentDistance t x P c T = F.tangentDistance t x Q c T :=
  (e.onCommonWindow (tangentWindow_subset_Iic I t c T)
    (tangentWindow_subset_Iic I t c T)).fDistance_eq_right (empty_subset _) _

end BryantBlueprint.SphericalEnd
