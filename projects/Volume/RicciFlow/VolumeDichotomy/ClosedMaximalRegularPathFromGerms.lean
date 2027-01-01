/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-! # Maximal continuation from locally represented paths on open intervals -/
noncomputable section
open Set Filter
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- The union of all solution intervals through the same value carries a solution.
The curve is uniquely determined on its maximal interval, including portions
obtained by continuation through a succession of different local charts. -/
theorem closedRegularPath_maximal_of_germ_uniqueness {X : Type*}
    (good : ℝ → (ℝ → X) → Prop)
    (locality : ∀ t c d, good t c → c =ᶠ[𝓝 t] d → good t d)
    (unique : ∀ (J : Set ℝ), IsOpen J → IsPreconnected J → ∀ c d : ℝ → X,
      (∀ t ∈ J, good t c) → (∀ t ∈ J, good t d) → ∀ q ∈ J, c q = d q → EqOn c d J)
    (t₀ : ℝ) (x : X)
    (seed : ∃ (J : Set ℝ) (c : ℝ → X), IsOpen J ∧ IsPreconnected J ∧ t₀ ∈ J ∧
      c t₀ = x ∧ ∀ q ∈ J, good q c) :
    ∃ (I : Set ℝ) (c : ℝ → X), IsOpen I ∧ IsPreconnected I ∧ t₀ ∈ I ∧ c t₀ = x ∧
      (∀ q ∈ I, good q c) ∧ ∀ (J : Set ℝ) (d : ℝ → X), IsOpen J → IsPreconnected J →
        t₀ ∈ J → d t₀ = x → (∀ q ∈ J, good q d) → J ⊆ I ∧ EqOn c d J := by
  classical
  let S := {p : Set ℝ × (ℝ → X) // IsOpen p.1 ∧ IsPreconnected p.1 ∧ t₀ ∈ p.1 ∧
    p.2 t₀ = x ∧ ∀ q ∈ p.1, good q p.2}
  let I := ⋃ s : S, s.val.1
  have shared (s r : S) : EqOn s.val.2 r.val.2 (s.val.1 ∩ r.val.1) := by
    have pre := (s.property.2.1.ordConnected.inter r.property.2.1.ordConnected).isPreconnected
    exact unique _ (s.property.1.inter r.property.1) pre _ _
      (fun t ht => s.property.2.2.2.2 t ht.1) (fun t ht => r.property.2.2.2.2 t ht.2)
      t₀ ⟨s.property.2.2.1,r.property.2.2.1⟩ (s.property.2.2.2.1.trans r.property.2.2.2.1.symm)
  let chooseSeg (q : ℝ) (hq : q ∈ I) : S := (mem_iUnion.mp hq).choose
  have member (q : ℝ) (hq : q ∈ I) : q ∈ (chooseSeg q hq).val.1 :=
    (mem_iUnion.mp hq).choose_spec
  let c (q : ℝ) := if hq : q ∈ I then (chooseSeg q hq).val.2 q else x
  have agrees (s : S) : EqOn c s.val.2 s.val.1 := by
    intro q hq
    have hin : q ∈ I := mem_iUnion.mpr ⟨s,hq⟩
    exact (dite_eq_left hin).trans (shared (chooseSeg q hin) s ⟨member q hin,hq⟩)
  obtain ⟨J,d,op,pre,inside,hit,path⟩ := seed
  let s₀ : S := ⟨(J,d),op,pre,inside,hit,path⟩
  have initial : t₀ ∈ I := mem_iUnion.mpr ⟨s₀,inside⟩
  refine ⟨I,c,isOpen_iUnion (fun s : S => s.property.1),
    isPreconnected_iUnion ⟨t₀,mem_iInter.mpr (fun s => s.property.2.2.1)⟩
      (fun s : S => s.property.2.1),initial,(agrees s₀ inside).trans hit,?_,?_⟩
  · intro q hq
    let s := chooseSeg q hq
    have hs : q ∈ s.val.1 := member q hq
    exact locality q s.val.2 c (s.property.2.2.2.2 q hs)
      (Filter.mem_of_superset (s.property.1.mem_nhds hs) (fun _ h => (agrees s h).symm))
  · intro K η ko kp ki kx kg
    let s : S := ⟨(K,η),ko,kp,ki,kx,kg⟩
    exact ⟨subset_iUnion (fun r : S => r.val.1) s,agrees s⟩

end RicciFlow.VolumeDichotomy
