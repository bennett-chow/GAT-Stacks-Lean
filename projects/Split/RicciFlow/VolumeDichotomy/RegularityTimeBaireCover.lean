/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireDifference
import Mathlib.Topology.Baire.Lemmas

/-! # A closed time cover from literal spatial finite differences -/
noncomputable section
open Set TopologicalSpace
namespace RicciFlow.VolumeDichotomy

/-- Bounds on point samples and genuine finite differences, rather than on
possibly discontinuous-in-time derivatives. -/
def regularityTimeDifferenceBoundSet
    {T E : Type*} [NormedAddCommGroup E] (u : T → E → ℝ) (K : Set E) (m : ℝ) : Set T :=
  ⋂ x : K, {t | |u t x.val| ≤ m} ∩
    (⋂ w : {w : E // x.val + w ∈ K},
      {t | |u t (x.val+w.val)-u t x.val| ≤ m*‖w.val‖}) ∩
    (⋂ w : {w : E // x.val+w ∈ K ∧ x.val-w ∈ K},
      {t | |u t (x.val+w.val)-2*u t x.val+u t (x.val-w.val)| ≤ m*‖w.val‖^2})

/-- Pointwise continuity in time makes each member of the difference cover
closed. No continuity of spatial derivatives in time is asserted or assumed. -/
theorem regularityTimeDifferenceBoundSet_isClosed
    {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E]
    (u : T → E → ℝ) (K : Set E) (m : ℝ)
    (ht : ∀ x ∈ K, Continuous (fun t => u t x)) :
    IsClosed (regularityTimeDifferenceBoundSet u K m) := by
  apply isClosed_iInter
  intro x
  apply IsClosed.inter
  · apply IsClosed.inter
    · exact isClosed_le (ht x.val x.property).abs continuous_const
    · apply isClosed_iInter
      intro w
      exact isClosed_le ((ht _ w.property).sub (ht _ x.property)).abs continuous_const
  · apply isClosed_iInter
    intro w
    exact isClosed_le (((ht _ w.property.1).sub
      (continuous_const.mul (ht _ x.property))).add (ht _ w.property.2)).abs continuous_const

/-- Smooth individual slices on one compact convex set supply the full
countable closed cover. Its constants are chosen per slice; Baire subsequently
selects a common bound on a relatively open part of any closed time set. -/
theorem iUnion_regularityTimeDifferenceBoundSet
    {T E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : T → E → ℝ) {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hu : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (u t)) :
    ⋃ m : ℕ, regularityTimeDifferenceBoundSet u K m = univ := by
  apply eq_univ_of_forall
  intro t
  obtain ⟨N, hN, hval, hfirst, hsecond⟩ :=
    exists_compact_slice_difference_bound hK hconv (hu t)
  obtain ⟨m, hm⟩ := exists_nat_ge N
  refine mem_iUnion.mpr ⟨m, mem_iInter.mpr fun x => ?_⟩
  refine ⟨⟨(hval x.val x.property).trans hm, mem_iInter.mpr fun w => ?_⟩,
    mem_iInter.mpr fun w => ?_⟩
  · exact (hfirst x.val x.property w.val w.property).trans (by gcongr)
  · exact (hsecond x.val x.property w.val w.property.1 w.property.2).trans (by gcongr)

end RicciFlow.VolumeDichotomy
