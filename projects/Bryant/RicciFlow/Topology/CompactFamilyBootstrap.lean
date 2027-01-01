/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Push

/-!
# Compact families with uniform improvement
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
namespace TopologicalSpace
/-- A compact family of sets cannot reach a bad threshold when every positive
fiber is approximated from smaller fibers and strict control improves uniformly. -/
theorem compact_family_bootstrap {X : Type*} [TopologicalSpace X]
    (C : ℝ → Set X) (F : X → ℝ) {c L : ℝ} (hcL : c < L)
    (hgraph : IsCompact {p : ℝ × X | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ C p.1})
    (hF : Continuous F)
    (hzero : ∀ x ∈ C 0, F x < L)
    (happrox : ∀ ρ ∈ Ioc (0 : ℝ) 1, C ρ ⊆ closure (⋃ σ ∈ Ioo (0 : ℝ) ρ, C σ))
    (himprove : ∀ ρ ∈ Ioc (0 : ℝ) 1,
      (∀ x ∈ C ρ, F x < L) → ∀ x ∈ C ρ, F x ≤ c) :
    ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ x ∈ C ρ, F x < L := by
  by_contra hn
  push Not at hn
  obtain ⟨ρ,hρ,x,hx,hbad⟩ := hn
  let B : Set (ℝ × X) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ C p.1} ∩
    {p | L ≤ F p.2}
  have hB : IsCompact B :=
    hgraph.inter_right (isClosed_le continuous_const (hF.comp continuous_snd))
  obtain ⟨p,hp,hmin⟩ := hB.exists_isMinOn
    (show B.Nonempty from ⟨(ρ,x),⟨⟨hρ,hx⟩,hbad⟩⟩) continuous_fst.continuousOn
  have hp0 : 0 < p.1 := by
    by_contra hn
    have he : p.1 = 0 := le_antisymm (le_of_not_gt hn) hp.1.1.1
    have hx0 : p.2 ∈ C 0 := he ▸ hp.1.2
    exact (not_lt_of_ge hp.2) (hzero p.2 hx0)
  have hsmall (σ : ℝ) (hσ : σ ∈ Ioo (0 : ℝ) p.1) (y : X) (hy : y ∈ C σ) :
      F y < L := by
    by_contra hn
    have hh := hmin (show (σ,y) ∈ B from
      ⟨⟨⟨hσ.1.le,hσ.2.le.trans hp.1.1.2⟩,hy⟩,le_of_not_gt hn⟩)
    exact (not_le_of_gt hσ.2) hh
  have hbound : ∀ y ∈ ⋃ σ ∈ Ioo (0 : ℝ) p.1, C σ, F y ≤ c := by
    intro y hy
    rcases mem_iUnion.mp hy with ⟨σ,hy⟩
    rcases mem_iUnion.mp hy with ⟨hσ,hy⟩
    exact himprove σ ⟨hσ.1,hσ.2.le.trans hp.1.1.2⟩ (hsmall σ hσ) y hy
  have hlim := le_on_closure hbound hF.continuousOn continuousOn_const
    (happrox p.1 ⟨hp0,hp.1.1.2⟩ hp.1.2)
  exact (not_le_of_gt hcL) (hp.2.trans hlim)
end TopologicalSpace
