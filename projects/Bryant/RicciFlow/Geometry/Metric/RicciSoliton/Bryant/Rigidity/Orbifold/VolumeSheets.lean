/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.EndChart

/-! # Finite sheets of a chart over a regular point

All the lifts over a regular point are distinct. Changes from its injective
centered chart give local inverse branches. After shrinking once, their images
are disjoint and account for every lift over the neighborhood. -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X]

/-- A list of distinct lifts indexed by the whole local group exhausts the fiber. -/
theorem Chart.exhaust_fiber (c : Chart X) {b : c.group → c.Domain} (hb : Function.Injective b)
    (w : c.Domain) (heq : ∀ γ, c.project w = c.project (b γ)) : ∃ γ, b γ = w := by
  classical
  let _ : Finite c.group := c.finite
  have hex (γ : c.group) : ∃ δ : c.group, c.move δ.val w = b γ := by
    obtain ⟨δ, hδ, he⟩ := (c.fibers _ _).mp (heq γ)
    exact ⟨⟨δ, hδ⟩, Subtype.ext he⟩
  choose k hk using hex
  have hinj : Function.Injective k := by
    intro a b h
    apply hb
    rw [← hk a, ← hk b, h]
  obtain ⟨γ, hγ⟩ := (Finite.surjective_of_injective hinj) 1
  exact ⟨γ, (hk γ).symm.trans (hγ ▸ rfl)⟩

/-- Regular isotropy acts freely on the fiber through this lift. -/
theorem Atlas.injective_moves_of_regular (A : Atlas X) (p : X) (u : (A.chart p).Domain)
    (h : A.Regular ((A.chart p).project u)) :
    Function.Injective (fun γ : (A.chart p).group => (A.chart p).move γ.val u) := by
  let c := A.chart p
  have : Subsingleton (c.stabilizer u) := (A.regular_project_iff p u).mp h
  intro γ δ hEq
  have hval := congrArg Subtype.val hEq
  change γ.val u.val = δ.val u.val at hval
  have hx : δ.val⁻¹ * γ.val ∈ c.stabilizer u :=
    ⟨c.group.mul_mem (c.group.inv_mem δ.property) γ.property, by
      change δ.val.symm (γ.val u.val) = u.val
      rw [hval, LinearIsometryEquiv.symm_apply_apply]⟩
  have he := congrArg Subtype.val
    (Subsingleton.elim (⟨δ.val⁻¹ * γ.val, hx⟩ : c.stabilizer u) 1)
  change δ.val⁻¹ * γ.val = 1 at he
  exact Subtype.ext ((inv_mul_eq_one.mp he).symm)

namespace Atlas

/-- Inverse sheets from the regular centered chart, indexed by the local group
of the other chart. Each branch is an actual smooth change. -/
structure Sheets (A : Atlas X) (p q : X) (u : (A.chart p).Domain) where
  branch : ∀ γ : (A.chart p).group, Change (A.chart q) (A.chart p)
    (A.chart q).origin ((A.chart p).move γ.val u)
  window : TopologicalSpace.Opens (A.chart q).Domain
  contains : (A.chart q).origin ∈ window
  source : ∀ γ, (window : Set (A.chart q).Domain) ⊆ (branch γ).lift.source
  distinct : ∀ z ∈ window, Function.Injective (fun γ => (branch γ).lift z)

theorem exists_sheets (A : Atlas X) (p q : X) (u : (A.chart p).Domain)
    (hu : (A.chart p).project u = q) (hq : A.Regular q) : Nonempty (A.Sheets p q u) := by
  classical
  let c := A.chart p
  let d := A.chart q
  let _ : Finite c.group := c.finite
  have branches (γ : c.group) : Nonempty (Change d c d.origin (c.move γ.val u)) :=
    A.compatible q p _ _ ((A.center q).trans ((c.project_move γ u).trans hu).symm)
  let T := fun γ => (branches γ).some
  have hdis : Function.Injective (fun γ : c.group => c.move γ.val u) :=
    A.injective_moves_of_regular p u (hu ▸ hq)
  have hsrc : ∀ᶠ z : d.Domain in 𝓝 d.origin, ∀ γ, z ∈ (T γ).lift.source :=
    eventually_all.mpr fun γ => (T γ).lift.open_source.mem_nhds (T γ).source
  have hpair (γ δ : c.group) : ∀ᶠ z in 𝓝 d.origin,
      γ ≠ δ → (T γ).lift z ≠ (T δ).lift z := by
    by_cases he : γ = δ
    · exact .of_forall fun _ h => (h he).elim
    have hne : (T γ).lift d.origin ≠ (T δ).lift d.origin := by
      rw [(T γ).at_base, (T δ).at_base]
      exact hdis.ne he
    have hT (a : c.group) := ((T a).lift.contMDiffOn_toFun.contMDiffAt
      ((T a).lift.open_source.mem_nhds (T a).source)).continuousAt
    have hpos := ((hT γ).dist (hT δ)).eventually (lt_mem_nhds (dist_pos.mpr hne))
    exact hpos.mono fun _ h _ => dist_pos.mp h
  have hone := hsrc.and (eventually_all.mpr fun γ => eventually_all.mpr fun δ => hpair γ δ)
  obtain ⟨U, hU, ho, hz⟩ := mem_nhds_iff.mp hone
  exact ⟨⟨T, ⟨U, ho⟩, hz, fun γ _ hw => (hU hw).1 γ, fun _ hw γ δ he =>
    not_not.mp fun h => (hU hw).2 γ δ h he⟩⟩

end Atlas
end BryantOrbifold
