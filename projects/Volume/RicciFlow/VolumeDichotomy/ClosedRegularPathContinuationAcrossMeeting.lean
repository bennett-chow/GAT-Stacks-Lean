/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMaximalRegularPathFromGerms

/-! # Rebase the maximal interval at a meeting point of two regular paths -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Any local solution meeting a maximal solution at an interior time is already
contained in the maximal one. The local interval need not contain the original
initial time. This is the continuation criterion used at a possible finite exit. -/
theorem closedRegularPath_absorbs_rebased_interval {X : Type*} (G : ℝ → (ℝ → X) → Prop)
    (locality : ∀ q c d, G q c → c =ᶠ[𝓝 q] d → G q d)
    (unique : ∀ (S : Set ℝ), IsOpen S → IsPreconnected S → ∀ c d : ℝ → X,
      (∀ q ∈ S, G q c) → (∀ q ∈ S, G q d) → ∀ p ∈ S, c p = d p → EqOn c d S)
    {I : Set ℝ} (oi : IsOpen I) (pi : IsPreconnected I) (c : ℝ → X) {s : ℝ} (si : s ∈ I)
    (sol : ∀ q ∈ I, G q c)
    (maximal : ∀ (S : Set ℝ) (p : ℝ → X), IsOpen S → IsPreconnected S → s ∈ S →
      p s = c s → (∀ q ∈ S, G q p) → S ⊆ I)
    {J : Set ℝ} (oj : IsOpen J) (pj : IsPreconnected J) (d : ℝ → X) (other : ∀ q ∈ J, G q d)
    {r : ℝ} (ri : r ∈ I) (rj : r ∈ J) (hit : c r = d r) :
    J ⊆ I ∧ EqOn c d J := by
  classical
  have agree : EqOn c d (I ∩ J) :=
    unique _ (oi.inter oj) (pi.ordConnected.inter pj.ordConnected).isPreconnected c d
      (fun q hq => sol q hq.1) (fun q hq => other q hq.2) r ⟨ri,rj⟩ hit
  let p (q : ℝ) := if q ∈ I then c q else d q
  have left : EqOn c p I := fun q hq => (ite_eq_left hq).symm
  have right : EqOn d p J := by
    intro q hq
    by_cases h : q ∈ I
    · exact (agree ⟨h,hq⟩).symm.trans (ite_eq_left h).symm
    · exact (ite_eq_right h).symm
  have unionSub : I ∪ J ⊆ I := by
    apply maximal (I ∪ J) p (oi.union oj) (pi.union' ⟨r,ri,rj⟩ pj)
      (Or.inl si) (left si).symm
    intro q hq
    rcases hq with hi | hj
    · exact locality q c p (sol q hi)
        (Filter.mem_of_superset (oi.mem_nhds hi) (fun _ h => left h))
    · exact locality q d p (other q hj)
        (Filter.mem_of_superset (oj.mem_nhds hj) (fun _ h => right h))
  have incl : J ⊆ I := subset_union_right.trans unionSub
  exact ⟨incl,fun _ h => agree ⟨incl h,h⟩⟩

end RicciFlow.VolumeDichotomy
