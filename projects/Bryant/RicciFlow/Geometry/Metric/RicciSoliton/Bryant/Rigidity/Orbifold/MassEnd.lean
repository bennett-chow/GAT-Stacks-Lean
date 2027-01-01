/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.ExteriorCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Integrability

/-! # Compact core of the actual mass chart in an orbifold -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

namespace BryantOrbifold.SmoothExterior

variable {X : Type*} [TopologicalSpace X] {A : Atlas X} {g : RiemannianMetric A}
  {f : SmoothFunction A} {N : Type*} [TopologicalSpace N] [ChartedSpace V N]
  [IsManifold model ∞ N] (E : SmoothExterior g f N)

/-- A closed subset cut off from a far regular superlevel is compact even if the
chosen smooth exterior omits the entire low-potential region. -/
theorem compact_complement_of_superlevel (hproper : IsProperMap (f : X → ℝ))
    (hnon : ∀ p, 0 ≤ f p) {U : Set X} (hU : IsOpen U) {S : ℝ}
    (hsup : ∀ x, S < f x → x ∈ U) : IsCompact Uᶜ := by
  refine (hproper.isCompact_preimage (isCompact_Icc (a := 0) (b := S))).of_isClosed_subset
    hU.isClosed_compl fun x hx => ⟨hnon x, le_of_not_gt fun h => hx (hsup x h)⟩

variable (m : BryantModel) {s c : ℝ} (hs : 0 < s) (hc : 0 < s + c)
  (e : PartialDiffeomorph model model V N ∞) (he : e.source = {x | s < ‖x‖})
  (het : e.target = {y | s < E.potential y}) (hf : ∀ y ∈ e.source, E.potential (e y) = ‖y‖)

include he het

theorem mass_target_compact (hproper : IsProperMap (f : X → ℝ)) (hnon : ∀ p, 0 ≤ f p) :
    IsCompact (E.composite ((m.massChart hs hc).trans e)).targetᶜ := by
  apply compact_complement_of_superlevel hproper hnon (E.composite _).open_target
    (S := max E.threshold s)
  intro x hx
  have hp : x ∈ E.project.target := E.target_eq ▸ (le_max_left ..).trans_lt hx
  refine ⟨hp, ?_⟩
  change E.project.symm x ∈ ((m.massChart hs hc).trans e).target
  rw [m.massComposite_target hs hc e he, het]
  change s < E.potential (E.project.symm x)
  rw [E.potential_symm hp]
  exact (le_max_right ..).trans_lt hx

include hf

/-- The complement is compact at every larger mass radius, with properness taken
on the whole orbifold and the model radial inverse taken in the same end chart. -/
theorem mass_image_compact (hproper : IsProperMap (f : X → ℝ)) (hnon : ∀ p, 0 ≤ f p)
    {R : ℝ} (hR : m.massRadius (s + c) < R) :
    IsCompact ((E.composite ((m.massChart hs hc).trans e)) '' {y | R < ‖y‖})ᶜ := by
  let χ := (m.massChart hs hc).trans e
  let H := E.composite χ
  have hsrc : H.source = {y | m.massRadius (s + c) < ‖y‖} :=
    (E.source_composite χ).trans (m.massComposite_source hs hc e he)
  have hsub : {y : V | R < ‖y‖} ⊆ H.source := fun y hy => hsrc ▸ hR.trans hy
  apply compact_complement_of_superlevel hproper hnon
    (H.isOpen_image_of_subset_source (isOpen_lt continuous_const continuous_norm) hsub)
    (S := max E.threshold (m.massPotential R - c))
  intro x hx
  have hp : x ∈ E.project.target := E.target_eq ▸ (le_max_left ..).trans_lt hx
  have hpx : m.massPotential R - c < E.potential (E.project.symm x) :=
    (E.potential_symm hp).symm ▸ (le_max_right ..).trans_lt hx
  have ht : E.project.symm x ∈ χ.target := by
    rw [m.massComposite_target hs hc e he, het]
    exact (m.shiftInverse_gt hc hR).trans hpx
  let y := χ.symm (E.project.symm x)
  have hy : m.massRadius (s + c) < ‖y‖ := by
    have hy' : y ∈ χ.source := χ.map_target ht
    rwa [m.massComposite_source hs hc e he] at hy'
  have hyx : χ y = E.project.symm x := χ.right_inv ht
  have hpot : E.potential (χ y) = m.massPotential ‖y‖ - c :=
    (hf _ (m.massChart_maps hs hc e he hy)).trans (m.norm_massChart hs hc hy)
  rw [hyx] at hpot
  refine ⟨y, ?_, (congrArg E.project hyx).trans (E.project.right_inv hp)⟩
  change R < ‖y‖
  by_contra! hle
  have hmono := m.massPotential_strictMono.monotoneOn ((m.massRadius_pos hc).trans hy)
    ((m.massRadius_pos hc).trans hR) hle
  change m.massPotential ‖y‖ ≤ m.massPotential R at hmono
  linarith only [hmono, hpx, hpot]

end BryantOrbifold.SmoothExterior
