/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Isotropy

/-! # Uniform shortcut in the tangent cone at an isolated orbifold point -/
noncomputable section
open Set
open scoped Manifold
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- For two arbitrary vectors at a singular center some representative of the
first orbit has a nonobtuse angle to the second. Consequently its squared chord
is bounded by the sum of their squared lengths. -/
theorem RiemannianMetric.exists_orbit_chord_sq_le_add (g : RiemannianMetric A) (p : X)
    (hs : ¬ A.Regular p) (u v : V) :
    ∃ a : (A.chart p).group,
      (g.lift p).inner (A.chart p).origin (a.val u - v) (a.val u - v) ≤
        (g.lift p).inner (A.chart p).origin u u + (g.lift p).inner (A.chart p).origin v v := by
  classical
  let c := A.chart p
  let : Finite c.group := c.finite
  let : Fintype c.group := Fintype.ofFinite _
  let Q : V →L[ℝ] V →L[ℝ] ℝ := (g.lift p).inner c.origin
  let s := ∑ a : c.group, a.val u
  have hf (a : c.group) : a.val s = s := by
    dsimp only [s]
    rw [map_sum]
    exact Equiv.sum_comp (Equiv.mulLeft a) (fun b : c.group => b.val u)
  have hs0 : s = 0 := by
    by_contra hn
    apply hs
    refine ⟨fun a b => Subtype.ext ?_⟩
    exact (c.free_off_center a.val a.2 s hn (hf a)).trans
      (c.free_off_center b.val b.2 s hn (hf b)).symm
  have hex : ∃ a : c.group, 0 ≤ Q (a.val u) v := by
    by_contra! h
    have hneg : (∑ a : c.group, Q (a.val u) v) < 0 :=
      Finset.sum_neg (fun a _ => h a) Finset.univ_nonempty
    have heq : (∑ a : c.group, Q (a.val u) v) = Q s v := by
      simp [s,map_sum]
    rw [heq,hs0,map_zero,zero_apply] at hneg
    exact lt_irrefl _ hneg
  obtain ⟨a,ha⟩ := hex
  have hinv := g.invariant p a c.origin u u
  have ho : c.move a.val c.origin = c.origin := Subtype.ext (map_zero a.val)
  rw [ho] at hinv
  change Q (a.val u) (a.val u) = Q u u at hinv
  have hsym : Q v (a.val u) = Q (a.val u) v := (g.lift p).symm c.origin v (a.val u)
  refine ⟨a,?_⟩
  change Q (a.val u-v) (a.val u-v) ≤ Q u u + Q v v
  simp only [map_sub,sub_apply]
  linarith

end BryantOrbifold
