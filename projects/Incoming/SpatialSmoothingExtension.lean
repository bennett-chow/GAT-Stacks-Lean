/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu restart argument.
-/
import RicciFlow.Analysis.Elliptic.LocalResolutionExtension

/-! # A bounded local extension criterion for the spatial limit

A real limsup need not encode a pole with value minus infinity. The
admissible potentials are bounded. Restrict local extension to that
case and prove equality of the entire admissible class.
-/

open Filter Set Real MeasureTheory
open scoped Topology

namespace MMPCheck

/-- Only continuous regular representatives that are locally bounded
on both sides require a geometric extension theorem. On every bounded
potential the new and old ambient tests agree. -/
theorem spatial_bounded_cover
    {X Y J : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {n : ℕ} {C : RegularMassChart X Y n}
    {τ : Measure X} {m : (X → ℝ) → Measure X} (A : PotentialCover C.inclusion J)
    (di : IsDenseInducing C.inclusion)
    (charts : ∀ x, map (C.chart x) (𝓝 0) = 𝓝 x)
    (reg : C.HasRegularGeometry τ m A)
    (ext : ∀ j, ∀ f : X → ℝ, (fun z : C.inclusion ⁻¹' A.U j => f z) ∈ A.regular j →
      ContinuousOn f (C.inclusion ⁻¹' A.U j) →
      (∀ y ∈ A.U j, ∃ a b, ∀ᶠ z in comap C.inclusion (𝓝 y), f z ∈ Icc a b) →
      (fun y : A.U j => regularUpper C.inclusion f y) ∈ A.ambient j) :
    ∃ B : PotentialCover C.inclusion J, B.admissible = A.admissible ∧
      C.HasRegularGeometry τ m B ∧ B.ExtendsLocal := by
  let B : PotentialCover C.inclusion J := { A with
    regular := fun j => A.regular j ∩ {f | Continuous f}
    ambient := fun j => {g | ∀ a b : ℝ,
      (∀ x : C.inclusion ⁻¹' A.U j,
        g ⟨C.inclusion x, x.property⟩ - A.primitive j (C.inclusion x) ∈ Icc a b) →
      g ∈ A.ambient j} }
  refine ⟨B, ?_, ?_, ?_⟩
  · ext u
    constructor
    · rintro ⟨⟨a, b, bound⟩, usc, tests⟩
      refine ⟨⟨a, b, bound⟩, usc, fun j => tests j a b ?_⟩
      intro x
      change u (C.inclusion x) + A.primitive j (C.inclusion x) -
        A.primitive j (C.inclusion x) ∈ Icc a b
      rw [add_sub_cancel_right]
      exact bound _
    rintro ⟨bound, usc, tests⟩
    exact ⟨bound, usc, fun j _ _ _ => tests j⟩
  · intro u smooth pos
    obtain ⟨test, law⟩ := reg u smooth pos
    have cu := RegularMassChart.continuous_of_centers charts smooth
    refine ⟨fun j => ⟨test j, ?_⟩, law⟩
    have cp : ContinuousOn (A.primitive j ∘ C.inclusion) (C.inclusion ⁻¹' A.U j) :=
      (A.continuous j).comp di.continuous.continuousOn (fun _ hx => hx)
    exact (cu.continuousOn.add cp).domRestrict
  intro j f test _ a b bounded
  have cf : ContinuousOn f (C.inclusion ⁻¹' A.U j) :=
    continuousOn_iff_continuous_domRestrict.mpr test.2
  refine ext j f test.1 cf ?_
  intro y hy
  have openY := (A.opened j).mem_nhds hy
  have cp := (A.continuous j).continuousAt openY
  let p := A.primitive j y
  have tend : Tendsto (A.primitive j ∘ C.inclusion) (comap C.inclusion (𝓝 y)) (𝓝 p) :=
    cp.tendsto.comp tendsto_comap
  have near : ∀ᶠ x in comap C.inclusion (𝓝 y), C.inclusion x ∈ A.U j :=
    tendsto_comap.eventually openY
  refine ⟨a + (p - 1), b + (p + 1), ?_⟩
  filter_upwards [near, tend.eventually (Ioo_mem_nhds (sub_lt_self p one_pos)
    (lt_add_of_pos_right p one_pos))] with x hx hp
  have cont := cf.continuousAt (((A.opened j).preimage di.continuous).mem_nhds hx)
  have value : regularUpper C.inclusion f (C.inclusion x) = f x := by
    unfold regularUpper
    rw [← di.nhds_eq_comap x]
    exact cont.tendsto.limsup_eq
  have pair : regularUpper C.inclusion f (C.inclusion x) - A.primitive j (C.inclusion x) ∈
      Icc a b := bounded ⟨x, hx⟩
  rw [value] at pair
  change A.primitive j (C.inclusion x) ∈ Ioo (p - 1) (p + 1) at hp
  exact ⟨by linarith only [pair.1, hp.1], by linarith only [pair.2, hp.2]⟩

end MMPCheck
