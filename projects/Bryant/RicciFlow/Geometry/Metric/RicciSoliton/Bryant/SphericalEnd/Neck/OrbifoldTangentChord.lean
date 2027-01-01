/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Metric

/-!
# Shortcuts at singular tangent cones of the effective orbifold

At the center of a singular chart, every pair of unit tangent vectors has
representatives in their isotropy orbits whose chord is shorter than two.
The norm is the actual lifted metric at the center. This is the tangent-space
obstruction to a minimizing geodesic passing through an isolated singular point
in J. Borzellino and S.-H. Zhu, *The splitting theorem for orbifolds*,
Proposition 7.
-/

open Set
open scoped Manifold
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- No two rays form a line through the vertex in the finite tangent quotient of
a genuine singular point. Their unit endpoints have quotient chord length below two. -/
theorem RiemannianMetric.exists_tangent_chord_sq_lt_four (g : RiemannianMetric A) (p : X)
    (hs : ¬ A.Regular p) (u v : V)
    (hu : (g.lift p).inner (A.chart p).origin u u = 1)
    (hv : (g.lift p).inner (A.chart p).origin v v = 1) :
    ∃ γ : (A.chart p).group,
      (g.lift p).inner (A.chart p).origin (γ.val u - v) (γ.val u - v) < 4 := by
  let c := A.chart p
  let Q : V →L[ℝ] V →L[ℝ] ℝ := (g.lift p).inner c.origin
  change Q u u = 1 at hu
  change Q v v = 1 at hv
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hγ : ∃ γ : c.group, γ.val u ≠ -v := by
    by_contra! h
    have hfix : u = -v := h 1
    apply hs
    refine ⟨fun a b => Subtype.ext ?_⟩
    have hid (a : c.group) : a.val = 1 :=
      c.free_off_center a.val a.property u hu0 ((h a).trans hfix.symm)
    exact (hid a).trans (hid b).symm
  obtain ⟨γ, hne⟩ := hγ
  refine ⟨γ, ?_⟩
  have hmv : c.move γ.val c.origin = c.origin := Subtype.ext (map_zero γ.val)
  have hlen := g.invariant p γ c.origin u u
  change (g.lift p).inner (c.move γ.val c.origin) (γ.val u) (γ.val u) = _ at hlen
  rw [hmv] at hlen
  change Q (γ.val u) (γ.val u) = Q u u at hlen
  rw [hu] at hlen
  have hpos := (g.lift p).pos c.origin (γ.val u + v)
    (show γ.val u + v ≠ 0 from fun h => hne (eq_neg_of_add_eq_zero_left h))
  change 0 < Q (γ.val u + v) (γ.val u + v) at hpos
  change Q (γ.val u - v) (γ.val u - v) < 4
  simp only [map_add, add_apply] at hpos
  simp only [map_sub, sub_apply]
  linarith

end BryantOrbifold
