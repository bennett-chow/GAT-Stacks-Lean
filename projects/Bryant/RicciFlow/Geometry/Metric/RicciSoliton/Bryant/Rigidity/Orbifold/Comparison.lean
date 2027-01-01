/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Metric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Endpoint

/-! # Scalar comparison on the whole orbifold

The minimum principle is used in the full uniformizing ball. Its open projection
transports the resulting neighborhood of equality to the underlying space. -/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold BryantBlueprint BryantComparison
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A} {φ : ℝ → ℝ}

theorem SolitonEquations.potential_nonneg (hs : SolitonEquations g f) (x : X) : 0 ≤ f x := by
  have h := (hs x).potential_nonneg (A.chart x).origin
  simpa only [SmoothFunction.lift_apply, A.center] using h

theorem SolitonEquations.scalar_pos (hs : SolitonEquations g f) (x : X) : 0 < g.scalar x :=
  (hs x).scalar_pos (A.chart x).origin

/-- Regular scalar contact for arbitrary isotropy, including an orbifold origin. -/
theorem regular_contact (hs : SolitonEquations g f) (hφ : ContDiff ℝ ∞ φ)
    (p : X) (hR : g.scalar p < 1) (hzero : g.scalar p = φ (f p))
    (hcomp : ∀ y, φ (f y) ≤ g.scalar y) (hODE : ∀ᶠ y in 𝓝 p, ProfileEquationAt φ (f y)) :
    ∀ᶠ y in 𝓝 p, g.scalar y = φ (f y) := by
  let c := A.chart p
  let z := c.origin
  have hcenter : c.project z = p := A.center p
  have hreg : gradFun (g.lift p) (f.lift p) z ≠ 0 := by
    intro h
    exact (ne_of_lt hR) (Local.scalar_eq_one_of_critical (hs p) z h)
  have hfp : f.lift p z = f p := congrArg f hcenter
  have hRz : metricScalarAt (g.lift p) z = φ (f.lift p z) := hfp.symm ▸ hzero
  have he := Local.regular_contact (hs p) hφ z hreg hRz
    (fun y => (g.scalar_project p y) ▸ hcomp (c.project y)) (by
      apply (c.eventually_project_iff z (fun y => ProfileEquationAt φ (f y))).mp
      rwa [hcenter])
  rw [← hcenter, c.eventually_project_iff]
  exact he.mono fun y hy => (g.scalar_project p y).trans hy

/-- Critical contact for a normalized potential minimum, proved in its full isotropy chart. -/
theorem critical_contact (hs : SolitonEquations g f) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2)) (p : X) (hfp : f p = 0)
    (hcomp : ∀ y, φ (f y) ≤ g.scalar y) (hODE : ∀ᶠ y in 𝓝 p, ProfileEquationAt φ (f y)) :
    ∀ᶠ y in 𝓝 p, g.scalar y = φ (f y) := by
  let c := A.chart p
  let z := c.origin
  have hcenter : c.project z = p := A.center p
  have hfp' : f.lift p z = 0 := (congrArg f hcenter).trans hfp
  have he := Local.critical_contact (hs p) hφ h₀ hp z hfp'
    (fun y => (g.scalar_project p y) ▸ hcomp (c.project y)) (by
      apply (c.eventually_project_iff z (fun y => ProfileEquationAt φ (f y))).mp
      rwa [hcenter])
  rw [← hcenter, c.eventually_project_iff]
  exact he.mono fun y hy => (g.scalar_project p y).trans hy

/-- Equality everywhere in the zero-shift case, including all singular points. -/
theorem zero_shift_scalar [PreconnectedSpace X] (hs : SolitonEquations g f) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2)) (hstrict : ∀ s > 0, φ s < 1)
    (hODE : ∀ s > 0, ProfileEquationAt φ s) (hmin : ∃ p, f p = 0)
    (hcomp : ∀ y, φ (f y) ≤ g.scalar y) : ∀ y, g.scalar y = φ (f y) := by
  let S := {y : X | g.scalar y = φ (f y)}
  have hF (y : X) : ProfileEquationAt φ (f y) := by
    rcases eq_or_lt_of_le (hs.potential_nonneg y) with h | h
    · rw [← h]
      unfold ProfileEquationAt
      rw [h₀, hp]
      ring
    · exact hODE _ h
  have hRle (x : X) : g.scalar x ≤ 1 := by
    have hx := (hs x).hamilton (A.chart x).origin
    have hq := metric_inner_self_nonneg (g.lift x) (A.chart x).origin
      (gradFun (g.lift x) (f.lift x) (A.chart x).origin)
    change metricScalarAt (g.lift x) (A.chart x).origin ≤ 1
    linarith only [hx, hq]
  have hclosed : IsClosed S := isClosed_eq g.continuous_scalar (hφ.continuous.comp f.continuous)
  have hopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change g.scalar x = φ (f x) at hx
    rcases lt_or_eq_of_le (hRle x) with hR | hR
    · exact regular_contact hs hφ x hR hx hcomp (Eventually.of_forall hF)
    · have hfx : f x = 0 := by
        by_contra h
        exact (ne_of_lt (hstrict _ (lt_of_le_of_ne (hs.potential_nonneg x) (Ne.symm h))))
          (hx.symm.trans hR)
      exact critical_contact hs hφ h₀ hp x hfx hcomp (Eventually.of_forall hF)
  obtain ⟨p, hfp⟩ := hmin
  have hpR : g.scalar p = 1 := le_antisymm (hRle p) (by simpa only [hfp, h₀] using hcomp p)
  have hS : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ
    ⟨p, hpR.trans (hfp ▸ h₀.symm)⟩
  exact fun y => (show y ∈ S by rw [hS]; trivial)

/-- Each zero of the normalized potential is isolated in the underlying quotient space. -/
theorem discrete_zero_set (hs : SolitonEquations g f) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : φ 0 = 1) (hp : deriv φ 0 = -(1 / 2))
    (hcomp : ∀ y, φ (f y) ≤ g.scalar y) : IsDiscrete {p : X | f p = 0} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hfp
  let c := A.chart p
  have hz : f.lift p c.origin = 0 := (congrArg f (A.center p)).trans hfp
  have hdis := Local.discrete_zero_set (hs p) hφ h₀ hp fun z =>
    (g.scalar_project p z) ▸ hcomp (c.project z)
  obtain ⟨U, hU, hcap⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hdis c.origin hz
  have horig : c.origin ∈ U ∩ {z | f.lift p z = 0} := hcap.symm ▸ mem_singleton _
  refine ⟨c.project '' U, c.open_project U hU, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨z, hzU, rfl⟩, hy⟩
    have hmem : z ∈ U ∩ {z | f.lift p z = 0} := ⟨hzU, hy⟩
    rw [hcap, mem_singleton_iff] at hmem
    exact (congrArg c.project hmem).trans (A.center p)
  · rintro rfl
    exact ⟨⟨c.origin, horig.1, A.center _⟩, hfp⟩

end BryantOrbifold
