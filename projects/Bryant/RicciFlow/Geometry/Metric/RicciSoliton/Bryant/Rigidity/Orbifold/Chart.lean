/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Contracts
import Mathlib.Topology.DiscreteSubset

/-! # Effective four-orbifold charts with isolated singularities

A centered uniformizing chart is an open ball modulo a finite subgroup of the
orthogonal group. Its projection is an open continuous map with precisely the group
orbits as fibers. A chart change is a smooth local diffeomorphism equivariant for an
isomorphism of the actual stabilizers at the two lifts. -/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold BryantBlueprint
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

abbrev V := Euc 4
abbrev model := 𝓘(ℝ, V)
abbrev Orthogonal := V ≃ₗᵢ[ℝ] V

/-- An open Euclidean ball as a smooth manifold in its own right. -/
def ballOpen (r : ℝ) : TopologicalSpace.Opens V := ⟨Metric.ball (0 : V) r, Metric.isOpen_ball⟩

/-- A centered uniformizing ball. The subgroup presentation ensures effectivity.
A nonidentity element has no fixed points away from the center. -/
structure Chart (X : Type*) [TopologicalSpace X] where
  radius : ℝ
  radius_pos : 0 < radius
  group : Subgroup Orthogonal
  finite : Finite group
  project : ballOpen radius → X
  continuous_project : Continuous project
  open_project : IsOpenMap project
  fibers : ∀ u v, project u = project v ↔ ∃ γ ∈ group, γ u.val = v.val
  free_off_center : ∀ γ ∈ group, ∀ u : V, u ≠ 0 → γ u = u → γ = 1

variable {X : Type*} [TopologicalSpace X]

namespace Chart

abbrev Domain (c : Chart X) := ↥(ballOpen c.radius)

/-- Origin of the uniformizing ball. -/
def origin (c : Chart X) : c.Domain := ⟨0, Metric.mem_ball_self c.radius_pos⟩

/-- Orthogonal maps preserve centered balls. -/
def move (c : Chart X) (γ : Orthogonal) (u : c.Domain) : c.Domain :=
  ⟨γ u.val, by
    have h := u.property
    change dist u.val 0 < c.radius at h
    change dist (γ u.val) 0 < c.radius
    simpa only [dist_zero_right, LinearIsometryEquiv.norm_map] using h⟩

@[simp] theorem project_move (c : Chart X) (γ : c.group) (u : c.Domain) :
    c.project (c.move γ.val u) = c.project u :=
  ((c.fibers u _).mpr ⟨γ.val, γ.property, rfl⟩).symm

/-- The isotropy group at a specified lift. -/
def stabilizer (c : Chart X) (u : c.Domain) : Subgroup Orthogonal where
  carrier := {γ | γ ∈ c.group ∧ γ u.val = u.val}
  one_mem' := ⟨c.group.one_mem, rfl⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨c.group.mul_mem ha.1 hb.1, by change a (b u.val) = u.val; rw [hb.2, ha.2]⟩
  inv_mem' := by
    intro a ha
    refine ⟨c.group.inv_mem ha.1, ?_⟩
    change a.symm u.val = u.val
    exact a.injective ((a.apply_symm_apply _).trans ha.2.symm)

@[simp] theorem stabilizer_origin (c : Chart X) : c.stabilizer c.origin = c.group := by
  ext γ
  change (γ ∈ c.group ∧ γ 0 = 0) ↔ _
  simp

theorem stabilizer_off_center (c : Chart X) (u : c.Domain) (hu : u.val ≠ 0) :
    c.stabilizer u = ⊥ := by
  ext γ
  constructor
  · intro h
    exact c.free_off_center γ h.1 u.val hu h.2
  · rintro rfl
    exact (c.stabilizer u).one_mem

/-- Local statements in the uniformizing ball descend to the image point. -/
theorem eventually_project_iff (c : Chart X) (u : c.Domain) (P : X → Prop) :
    (∀ᶠ y in 𝓝 (c.project u), P y) ↔ ∀ᶠ z in 𝓝 u, P (c.project z) := by
  rw [← c.open_project.map_nhds_eq (c.continuous_project.continuousAt (x := u))]
  rfl

end Chart

/-- Smooth orbifold change of coordinates, with its stabilizer homomorphism and
equivariance on the overlap of its domain with a translate. -/
structure Change (c d : Chart X) (u : c.Domain) (v : d.Domain) where
  lift : PartialDiffeomorph model model c.Domain d.Domain ∞
  source : u ∈ lift.source
  at_base : lift u = v
  groupIso : c.stabilizer u ≃* d.stabilizer v
  over_base : ∀ z ∈ lift.source, d.project (lift z) = c.project z
  equivariant : ∀ γ : c.stabilizer u, ∀ z ∈ lift.source, c.move γ.val z ∈ lift.source →
    lift (c.move γ.val z) = d.move (groupIso γ).val (lift z)

/-- Effective orbifold atlas with arbitrarily centered uniformizing balls.
Overlap compatibility is required for every pair of lifts of the same underlying point. -/
structure Atlas (X : Type*) [TopologicalSpace X] where
  chart : X → Chart X
  center : ∀ p, (chart p).project (chart p).origin = p
  compatible : ∀ p q u v, (chart p).project u = (chart q).project v →
    Nonempty (Change (chart p) (chart q) u v)

namespace Atlas

/-- Regularity means that the actual local isotropy group is trivial. -/
def Regular (A : Atlas X) (p : X) : Prop := Subsingleton (A.chart p).group

/-- The isotropy at any lift agrees with the centered definition of regularity. -/
theorem regular_project_iff (A : Atlas X) (p : X) (u : (A.chart p).Domain) :
    A.Regular ((A.chart p).project u) ↔ Subsingleton ((A.chart p).stabilizer u) := by
  let q := (A.chart p).project u
  obtain ⟨T⟩ := A.compatible p q u (A.chart q).origin (A.center q).symm
  have h := T.groupIso.toEquiv.subsingleton_congr
  rw [Chart.stabilizer_origin] at h
  exact h.symm

theorem regular_off_center (A : Atlas X) (p : X) (u : (A.chart p).Domain) (hu : u.val ≠ 0) :
    A.Regular ((A.chart p).project u) := by
  rw [A.regular_project_iff, Chart.stabilizer_off_center _ _ hu]
  infer_instance

/-- A centered chart contains at most its center as a singular point. -/
theorem regular_away_from_center (A : Atlas X) (p : X) (u : (A.chart p).Domain)
    (hu : (A.chart p).project u ≠ p) : A.Regular ((A.chart p).project u) := by
  apply A.regular_off_center
  intro hz
  have hzu : u = (A.chart p).origin := Subtype.ext hz
  exact hu (hzu ▸ A.center p)

theorem isOpen_regular (A : Atlas X) : IsOpen {p | A.Regular p} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h : ∀ᶠ z in 𝓝 (A.chart p).origin, A.Regular ((A.chart p).project z) :=
    Eventually.of_forall fun u => by
      by_cases h : (A.chart p).project u = p
      · rwa [h]
      · exact A.regular_away_from_center p u h
  change ∀ᶠ y in 𝓝 p, A.Regular y
  simpa only [A.center] using ((A.chart p).eventually_project_iff _ _).mpr h

theorem isDiscrete_singular (A : Atlas X) : IsDiscrete {p | ¬A.Regular p} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro p hp
  let U := range (A.chart p).project
  refine ⟨U, (A.chart p).open_project.isOpen_range, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨u, rfl⟩, hu⟩
    by_contra h
    exact hu (A.regular_away_from_center p u h)
  · intro hy
    have h : y = p := hy
    subst y
    exact ⟨⟨(A.chart p).origin, A.center p⟩, hp⟩

end Atlas

end BryantOrbifold
