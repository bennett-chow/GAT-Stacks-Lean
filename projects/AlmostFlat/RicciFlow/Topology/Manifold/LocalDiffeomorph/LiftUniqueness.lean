/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

/-! # Uniqueness of lifts on preconnected domains

The lifting maps need only be continuous, and the local diffeomorphism is
required only on the open region containing their images.
-/

noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff
namespace IsLocalDiffeomorphOn
variable {E F H K X Y A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace K Y] [TopologicalSpace A]

/-- Continuous lifts through a local diffeomorphism agree on a preconnected
domain if they have the same projection and agree at one point. -/
theorem eqOn_lifts_of_isPreconnected {f : X → Y} {U : Set X}
    (hloc : IsLocalDiffeomorphOn I J ∞ f U) (hU : IsOpen U)
    {S : Set A} (hS : IsPreconnected S) {u v : A → X}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (huU : MapsTo u S U) (hvU : MapsTo v S U)
    (hproj : EqOn (f ∘ u) (f ∘ v) S)
    {a : A} (ha : a ∈ S) (hpoint : u a = v a) : EqOn u v S := by
  let Uo : Opens X := ⟨U, hU⟩
  let fU : Uo → Y := fun x => f x
  let uS : S → Uo := fun x => ⟨u x, huU x.property⟩
  let vS : S → Uo := fun x => ⟨v x, hvU x.property⟩
  have huS : Continuous uS := hu.domRestrict.subtype_mk _
  have hvS : Continuous vS := hv.domRestrict.subtype_mk _
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  have hfU := (DifferentialGeometry.isLocalDiffeomorph_restrict_open Uo hloc).isLocalHomeomorph
  have heq : uS = vS := (T2Space.isSeparatedMap fU).eq_of_comp_eq
    hfU.isLocallyInjective
    huS hvS (funext fun x => hproj x.property) ⟨a, ha⟩ (Subtype.ext hpoint)
  intro x hx
  exact congrArg Subtype.val (congrFun heq ⟨x, hx⟩)

end IsLocalDiffeomorphOn
