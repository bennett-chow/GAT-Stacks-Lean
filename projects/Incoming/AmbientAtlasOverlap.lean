/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import AmbientAtlasGerms

/-! # Changes of potential on a reduced projective variety -/

noncomputable section
open Filter Set Topology
open scoped ContDiff

namespace MMPCheck.Projective

variable {Y β : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]

/-- Local potential changes, as identities of germs on the variety. -/
def RealPartChanges (w : Y → β → ℂ) (P : Y → Y → ℝ) : Prop :=
  ∀ g, ∀ᶠ t in 𝓝 g, ∃ f, ProjectiveGerm w t f ∧
    ∀ᶠ u in 𝓝 t, P t u - P g u = (f u).re

/-- The first chart has one fixed neighborhood. For each new center in
that neighborhood the holomorphic difference is written in the second
chart. The two chosen representatives need only agree as germs. -/
theorem ratio_overlap {w : Y → β → ℂ} (hw : RatioPatches w) (a : Y → β)
    (ha : ∀ y, w y (a y) ≠ 0) {P : Y → Y → ℝ} (hp : RealPartChanges w P)
    (Q : ∀ y, ({i // i ≠ a y} → ℂ) → ℝ)
    (he : ∀ g, ∀ᶠ t in 𝓝 g, Q g (affineRatios (a g) (w t)) = P g t) (g : Y) :
    let Z := fun y t => affineRatios (a y) (w t)
    ∃ U ∈ 𝓝 (Z g g),
      (∀ t, w t (a g) ≠ 0 → Z g t ∈ U → Q g (Z g t) = P g t) ∧
      ∀ t, w t (a g) ≠ 0 → Z g t ∈ U →
        ∃ G : ({i // i ≠ a t} → ℂ) → ℂ, ContDiffAt ℂ ω G (Z t t) ∧
          ∃ B ∈ 𝓝 (Z t t), ∀ u, w u (a t) ≠ 0 → Z t u ∈ B →
            Q t (Z t u) - Q g (Z g u) = (G (Z t u)).re := by
  intro Z
  obtain ⟨U, hu, hU⟩ := ratio_neighborhood hw (ha g)
    ((he g).and ((hp g).and (he g).eventually_nhds))
  refine ⟨U, hu, fun t ht hz => (hU t ht hz).1, ?_⟩
  intro t ht hz
  obtain ⟨-, ⟨f, hf, hsub⟩, heg⟩ := hU t ht hz
  obtain ⟨G, hG, heG⟩ := projective_germ_in_patch hw (ha t) hf
  refine ⟨G, hG, ?_⟩
  apply ratio_neighborhood hw (ha t)
  filter_upwards [he t, heg, hsub, heG] with u h₁ h₂ h₃ h₄
  exact (congrArg₂ (· - ·) h₁ h₂).trans (h₃.trans (congrArg Complex.re h₄))

end MMPCheck.Projective
end
