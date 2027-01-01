/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RadialClamping
public import TauCeti.Topology.Homotopy.AvoidPoint
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

/-! # A coordinate-ball complement retracts from the point-punctured manifold -/

public section

noncomputable section

open Set Metric Topology TopologicalSpace ContinuousMap

namespace Smoothability

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]

/-- Radial clamping in an actual chart gives a homotopy of the punctured space onto
the complement of an open coordinate ball, fixing that complement throughout. -/
private theorem exists_chartBall_retraction_of_nonempty (φ : OpenPartialHomeomorph X E) {r : ℝ}
    (hr : 0 < r) (hball : closedBall (0 : E) r ⊆ φ.target)
    [Nonempty ({φ.symm 0}ᶜ : Set X)] :
    ∃ g : C(({φ.symm 0}ᶜ : Set X), ({φ.symm 0}ᶜ : Set X)),
      (∀ x, (g x : X) ∉ φ.symm '' ball (0 : E) r) ∧
      Nonempty ((ContinuousMap.id _).HomotopyRel g
        {x : ({φ.symm 0}ᶜ : Set X) | (x : X) ∉ φ.symm '' ball (0 : E) r}) := by
  let p := φ.symm 0
  let U : Opens X := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  let ψ := φ.subtypeRestr (s := U) inferInstance
  have h0 : (0 : E) ∈ φ.target := hball (mem_closedBall_self hr.le)
  have hp : p ∈ φ.source := φ.map_target h0
  have hφp : φ p = 0 := φ.right_inv h0
  have hsource (x : U) : x ∈ ψ.source ↔ (x : X) ∈ φ.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    rfl
  have hcoord (x : U) : ψ x = φ x := rfl
  have htarget : ψ.target = φ.target \ {0} := by
    ext v
    simp only [ψ, OpenPartialHomeomorph.subtypeRestr_def,
      OpenPartialHomeomorph.trans_target, Opens.openPartialHomeomorphSubtypeCoe_target,
      mem_inter_iff, mem_preimage, mem_sdiff]
    change (v ∈ φ.target ∧ φ.symm v ∈ U) ↔ v ∈ φ.target ∧ v ∉ ({0} : Set E)
    constructor
    · rintro ⟨hv, hne⟩
      refine ⟨hv, ?_⟩
      intro he
      exact hne (congrArg φ.symm he)
    · rintro ⟨hv, hne⟩
      refine ⟨hv, ?_⟩
      intro he
      apply hne
      have h := congrArg φ he
      simpa only [φ.right_inv hv, hφp, mem_singleton_iff] using h
  have hne (x : U) (hx : x ∈ ψ.source) : ψ x ≠ 0 := by
    have h := ψ.map_source hx
    rw [htarget] at h
    exact h.2
  let w : U → E := fun x => radialClamp r (ψ x)
  have hw : ContinuousOn w ψ.source :=
    (continuousOn_radialClamp r).comp ψ.continuousOn (fun x hx => hne x hx)
  let K := φ.symm '' closedBall (0 : E) r
  have hK : IsClosed K :=
    ((isCompact_closedBall (0 : E) r).image_of_continuousOn
      (φ.continuousOn_symm.mono hball)).isClosed
  have hKS : (Subtype.val : U → X) ⁻¹' K ⊆ ψ.source := by
    intro x hx
    apply (hsource x).mpr
    obtain ⟨v, hv, he⟩ := hx
    exact he ▸ φ.map_target (hball hv)
  have hmove : {x : U | x ∈ ψ.source ∧ w x ≠ ψ x} ⊆
      (Subtype.val : U → X) ⁻¹' K := by
    intro x hx
    have hd : ‖ψ x‖ < r := lt_of_not_ge fun hd =>
      hx.2 (radialClamp_eq_self (hne x hx.1) hd)
    refine ⟨ψ x, ?_, ?_⟩
    · simpa only [mem_closedBall, dist_zero_right] using hd.le
    · exact φ.left_inv ((hsource x).mp hx.1)
  have hclosure : closure {x : U | x ∈ ψ.source ∧ w x ≠ ψ x} ⊆ ψ.source :=
    (closure_minimal hmove (hK.preimage continuous_subtype_val)).trans hKS
  have hseg (x : U) (hx : x ∈ ψ.source) : segment ℝ (ψ x) (w x) ⊆ ψ.target := by
    rw [htarget]
    exact segment_radialClamp_subset (hne x hx) (φ.map_source ((hsource x).mp hx)) hball
  let S : Set U := {x | (x : X) ∉ φ.symm '' ball (0 : E) r}
  have hfix (x : U) (hx : x ∈ S) (hxs : x ∈ ψ.source) : w x = ψ x := by
    apply radialClamp_eq_self (hne x hxs)
    by_contra hd
    apply hx
    exact ⟨ψ x, by simpa only [mem_ball, dist_zero_right] using (lt_of_not_ge hd),
      φ.left_inv ((hsource x).mp hxs)⟩
  obtain ⟨g, hg, hgout, H⟩ := (ContinuousMap.id U).exists_homotopyRel_of_segment_subset_target
    ψ hw hclosure hseg hfix
  refine ⟨g, ?_, H⟩
  intro x hx
  by_cases hxs : x ∈ ψ.source
  · have hwtarget : w x ∈ ψ.target := hseg x hxs (right_mem_segment ℝ (ψ x) (w x))
    have hgcoord : ψ (g x) = w x := by rw [hg x hxs, ψ.right_inv hwtarget]
    obtain ⟨v, hv, he⟩ := hx
    have hgv : ψ (g x) = v := by
      rw [hcoord, ← he, φ.right_inv (hball (ball_subset_closedBall hv))]
    have hnorm := le_max_right ‖ψ x‖ r
    rw [← norm_radialClamp r (hne x hxs)] at hnorm
    have hvnorm : ‖v‖ < r := by simpa only [mem_ball, dist_zero_right] using hv
    change r ≤ ‖w x‖ at hnorm
    rw [← hgcoord, hgv] at hnorm
    exact (not_lt_of_ge hnorm) hvnorm
  · have hnot : (x : X) ∉ φ.symm '' ball (0 : E) r := by
      rintro ⟨v, hv, he⟩
      exact hxs ((hsource x).mpr (he ▸ φ.map_target (hball (ball_subset_closedBall hv))))
    rw [hgout x hxs] at hx
    exact hnot hx

/-- The radial deformation has no nonemptiness hypothesis on the punctured space. -/
theorem exists_chartBall_retraction (φ : OpenPartialHomeomorph X E) {r : ℝ}
    (hr : 0 < r) (hball : closedBall (0 : E) r ⊆ φ.target) :
    ∃ g : C(({φ.symm 0}ᶜ : Set X), ({φ.symm 0}ᶜ : Set X)),
      (∀ x, (g x : X) ∉ φ.symm '' ball (0 : E) r) ∧
      Nonempty ((ContinuousMap.id _).HomotopyRel g
        {x : ({φ.symm 0}ᶜ : Set X) | (x : X) ∉ φ.symm '' ball (0 : E) r}) := by
  cases isEmpty_or_nonempty ({φ.symm 0}ᶜ : Set X) with
  | inl h =>
    let := h
    exact ⟨ContinuousMap.id _, fun x => isEmptyElim x,
      ⟨ContinuousMap.HomotopyRel.refl _ _⟩⟩
  | inr h =>
    let := h
    exact exists_chartBall_retraction_of_nonempty φ hr hball

omit [NormedSpace ℝ E] [ProperSpace E] [T2Space X] in
/-- Removing a positive-radius coordinate ball removes its center. -/
theorem chartBallComplement_subset_pointComplement (φ : OpenPartialHomeomorph X E)
    {r : ℝ} (hr : 0 < r) :
    (φ.symm '' ball (0 : E) r)ᶜ ⊆ ({φ.symm 0}ᶜ : Set X) := by
  intro x hx he
  exact hx ⟨0, mem_ball_self hr, he.symm⟩

/-- The actual inclusion of the coordinate-ball complement in the point complement
is a homotopy equivalence. -/
@[expose] def chartBallComplementHomotopyEquiv (φ : OpenPartialHomeomorph X E) {r : ℝ}
    (hr : 0 < r) (hball : closedBall (0 : E) r ⊆ φ.target) :
    ↥((φ.symm '' ball (0 : E) r)ᶜ) ≃ₕ ↥({φ.symm 0}ᶜ : Set X) := by
  let g := (exists_chartBall_retraction φ hr hball).choose
  have hg := (exists_chartBall_retraction φ hr hball).choose_spec
  let H := hg.2.some
  let i := ContinuousMap.inclusion (chartBallComplement_subset_pointComplement φ hr)
  let q : C(({φ.symm 0}ᶜ : Set X), ↥((φ.symm '' ball (0 : E) r)ᶜ)) :=
    ⟨fun x => ⟨(g x : X), hg.1 x⟩,
      (continuous_subtype_val.comp g.continuous).subtype_mk _⟩
  refine ⟨i, q, ?_, ?_⟩
  · have hqi : q.comp i = ContinuousMap.id _ := by
      ext x
      exact congrArg (Subtype.val : ({φ.symm 0}ᶜ : Set X) → X)
        (H.fst_eq_snd (x := i x) x.property).symm
    rw [hqi]
  · exact ⟨H.toHomotopy.symm⟩

@[simp]
theorem chartBallComplementHomotopyEquiv_apply (φ : OpenPartialHomeomorph X E) {r : ℝ}
    (hr : 0 < r) (hball : closedBall (0 : E) r ⊆ φ.target)
    (x : ↥((φ.symm '' ball (0 : E) r)ᶜ)) :
    chartBallComplementHomotopyEquiv φ hr hball x =
      ⟨x, chartBallComplement_subset_pointComplement φ hr x.property⟩ := rfl

end Smoothability
