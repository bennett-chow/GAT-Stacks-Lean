/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! # Sliding a decreasing reference profile along a proper exhaustion

The local PDE input is openness of the contact set for a global weak comparison.
Strict comparison at infinity is only required separately for each shift.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace BryantBlueprint

/-- At the limiting permitted shift the profile is a global lower bound. -/
theorem slide_profiles_of_open_contact {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f R : X → ℝ} {B : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf : IsProperMap f)
    (hf₀ : ∀ x, 0 ≤ f x) (hR : Continuous R) (hR₀ : ∀ x, 0 < R x)
    (hB : Continuous B) (hmono : AntitoneOn B (Ici 0)) (hlim : Tendsto B atTop (𝓝 0))
    (hend : ∀ c > a, ∃ S, ∀ x, S < f x → B (f x + c) < R x)
    (htip : ∃ p, f p = 0 ∧ ∀ c > a, B c < R p)
    (hcontact : ∀ c > a, (∀ x, B (f x + c) ≤ R x) →
      IsOpen {x | B (f x + c) = R x}) : ∀ x, B (f x + a) ≤ R x := by
  obtain ⟨p, hp, hp'⟩ := htip
  let J := Ioi a
  let C : Set ℝ := {c | ∀ x, B (f x + c) ≤ R x}
  have hclosed : IsClosed C := by
    change IsClosed {c | ∀ x, B (f x + c) ≤ R x}
    rw [show {c | ∀ x, B (f x + c) ≤ R x} = ⋂ x, {c | B (f x + c) ≤ R x} by ext; simp]
    exact isClosed_iInter fun x => isClosed_le
      (hB.comp (continuous_const.add continuous_id)) continuous_const
  have hlarge : ∃ b ∈ J, b ∈ C := by
    let d := a + 1
    have hd : a < d := by dsimp [d]; linarith
    obtain ⟨S, hS⟩ := hend d hd
    let K := f ⁻¹' Icc 0 (max 0 S)
    have hK : IsCompact K := hf.isCompact_preimage isCompact_Icc
    obtain ⟨q, _, hq⟩ := hK.exists_isMinOn (show K.Nonempty from
      ⟨p, show 0 ≤ f p ∧ f p ≤ max 0 S by rw [hp]; exact ⟨le_rfl, le_max_left ..⟩⟩)
      hR.continuousOn
    obtain ⟨b, hdb, hb⟩ := ((eventually_ge_atTop d).and
      (hlim.eventually (gt_mem_nhds (hR₀ q)))).exists
    have hb₀ : 0 ≤ b := ha.trans (hd.le.trans hdb)
    refine ⟨b, hd.trans_le hdb, fun x => ?_⟩
    by_cases hx : S < f x
    · exact (hmono (add_nonneg (hf₀ x) (ha.trans hd.le)) (add_nonneg (hf₀ x) hb₀)
        (add_le_add_right hdb _)).trans (hS x hx).le
    · exact (hmono hb₀ (add_nonneg (hf₀ x) hb₀) (le_add_of_nonneg_left (hf₀ x))).trans
        (hb.le.trans (hq ⟨hf₀ x, (le_of_not_gt hx).trans (le_max_right ..)⟩))
  have hstrict {c : ℝ} (hc : a < c) (hw : c ∈ C) (x : X) : B (f x + c) < R x := by
    apply lt_of_le_of_ne (hw x)
    intro heq
    have hcl : IsClopen {y | B (f y + c) = R y} :=
      ⟨isClosed_eq (hB.comp (hf.continuous.add continuous_const)) hR, hcontact c hc hw⟩
    have huniv := hcl.eq_univ ⟨x, heq⟩
    have hpz : p ∈ {y | B (f y + c) = R y} := huniv.symm ▸ mem_univ p
    exact (hp' c hc).ne (by simpa [hp] using hpz)
  have hopen : IsOpen ((↑) ⁻¹' C : Set J) := by
    apply isOpen_iff_mem_nhds.mpr
    intro c hc
    obtain ⟨d, had, hdc⟩ := exists_between (show a < (c : ℝ) from c.property)
    obtain ⟨S, hS⟩ := hend d had
    let K := f ⁻¹' Icc 0 S
    have hK : IsCompact K := hf.isCompact_preimage isCompact_Icc
    have hboth : Continuous (fun z : J × X => B (f z.2 + (z.1 : ℝ))) :=
      hB.comp ((hf.continuous.comp continuous_snd).add (continuous_subtype_val.comp continuous_fst))
    have hlocal : ∀ᶠ b : J in 𝓝 c, ∀ x ∈ K, B (f x + (b : ℝ)) < R x :=
      hK.eventually_forall_of_forall_eventually fun x _ =>
        hboth.continuousAt.eventually_lt (hR.comp continuous_snd).continuousAt (hstrict c.2 hc x)
    filter_upwards [hlocal, continuous_subtype_val.continuousAt.eventually
      (lt_mem_nhds hdc)] with b hb hdb
    intro x
    by_cases hx : S < f x
    · exact (hmono (add_nonneg (hf₀ x) (ha.trans had.le))
        (add_nonneg (hf₀ x) (ha.trans b.2.le)) (add_le_add_right hdb.le _)).trans (hS x hx).le
    · exact (hb x ⟨hf₀ x, le_of_not_gt hx⟩).le
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  obtain ⟨b, hJ, hb⟩ := hlarge
  have hall := (show IsClopen ((↑) ⁻¹' C : Set J) from
    ⟨hclosed.preimage continuous_subtype_val, hopen⟩).eq_univ ⟨⟨b, hJ⟩, hb⟩
  have hsubset : Ioi a ⊆ C := fun x hx =>
    show (⟨x, hx⟩ : J) ∈ (Subtype.val ⁻¹' C : Set J) from hall.symm ▸ mem_univ _
  exact (hclosed.closure_subset_iff.mpr hsubset) (by rw [closure_Ioi]; exact self_mem_Ici)

end BryantBlueprint
