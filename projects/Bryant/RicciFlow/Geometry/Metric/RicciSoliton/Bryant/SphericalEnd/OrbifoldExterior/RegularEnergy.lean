/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Isotropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.FieldRestriction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldScalarExhaustion

/-! # Regularity of high potential levels from scalar decay

A nonzero gradient at a centered lift would be a nonzero fixed vector of
its entire isotropy group. Freeness away from zero forces trivial isotropy.
-/
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- Every smooth orbifold vector field vanishes at an isolated singular point. -/
theorem VectorField.lift_eq_zero_at_singular (W : VectorField A) (p : X) (hp : ¬ A.Regular p) :
    W.lift p (A.chart p).origin = 0 := by
  let c := A.chart p
  let u : V := W.lift p c.origin
  by_contra hu
  apply hp
  have hf (a : c.group) : a.val u = u := by
    have h := (W.move_eq p a c.origin).symm
    have ho : c.move a.val c.origin = c.origin := Subtype.ext (map_zero a.val)
    rw [ho] at h
    exact h
  exact ⟨fun a b => Subtype.ext ((c.free_off_center a.val a.2 u hu (hf a)).trans
    (c.free_off_center b.val b.2 u hu (hf b)).symm)⟩

/-- A point with positive gradient energy is regular in the actual atlas. -/
theorem RiemannianMetric.regular_of_energy_pos (g : RiemannianMetric A) (f : SmoothFunction A)
    {p : X} (h : 0 < g.energy f p) : A.Regular p := by
  by_contra hp
  have hz := (g.gradient f).lift_eq_zero_at_singular p hp
  change gradFun (g.lift p) (f.lift p) (A.chart p).origin = 0 at hz
  change 0 < (g.lift p).inner _ (gradFun _ _ _) (gradFun _ _ _) at h
  simp only [hz,map_zero,lt_self_iff_false] at h

/-- At a positive Hamilton energy, scalar decay forces all singular points
into a fixed bounded potential sublevel. -/
theorem RiemannianMetric.exists_regular_superlevel (g : RiemannianMetric A)
    (f : SmoothFunction A) {C : ℝ} (hC : 0 < C)
    (hE : ∀ p, g.scalar p + g.energy f p = C) (hR : Tendsto g.scalar (cocompact X) (𝓝 0)) :
    ∃ b : ℝ, ∀ x, b < f x → A.Regular x := by
  obtain ⟨K,hK,hKR⟩ := mem_cocompact.mp (hR.eventually_lt_const hC)
  obtain ⟨b,hb⟩ := hK.bddAbove_image f.continuous.continuousOn
  refine ⟨b,fun x hx => g.regular_of_energy_pos f ?_⟩
  have hn : x ∉ K := fun h => hx.not_ge (hb (mem_image_of_mem _ h))
  have h := hKR hn
  change g.scalar x < C at h
  linarith [hE x]

end BryantOrbifold
