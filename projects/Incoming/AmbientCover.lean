/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the incoming ambient potentials.
-/
import IncomingEndpointClasses
import AmbientAtlasPullback

/-! # Ambient Kähler potentials on an open cover

At a point of a patch only a germ of an ambient strictly plurisubharmonic
representative is used. On an overlap the difference is the real part of
a holomorphic germ on the variety. Neither assertion asks for one common
ambient embedding for all patches.
-/

noncomputable section
open Filter Topology
open scoped ContDiff

namespace MMPCheck.Projective

variable {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]

/-- The potential on each open set is defined on the space of points.
Its values off that open set have no effect on the hypotheses. -/
structure KahlerCover (w : Y → β → ℂ) (ι : Type*) where
  domain : ι → Set Y
  potential : ι → Y → ℝ
  isOpen : ∀ j, IsOpen (domain j)
  covers : ∀ y, ∃ j, y ∈ domain j
  strict : ∀ j y, y ∈ domain j →
    ∃ (m : ℕ) (C : Y → Fin m → ℂ) (P : (Fin m → ℂ) → ℝ), AmbientEmbedding w y C ∧
      (∀ᶠ z in 𝓝 (C y), AmbientPositive P z) ∧ ∀ᶠ t in 𝓝 y, P (C t) = potential j t
  overlap : ∀ i j y, y ∈ domain i → y ∈ domain j →
    ∃ f, ProjectiveGerm w y f ∧ ∀ᶠ t in 𝓝 y, potential i t - potential j t = (f t).re

variable {w : Y → β → ℂ}

/-- Use one patch through each center for the construction. -/
def KahlerCover.atCenter (A : KahlerCover w ι) (y : Y) : Y → ℝ :=
  A.potential (A.covers y).choose

/-- A fixed first patch works for all neighboring centers. -/
theorem cover_changes (A : KahlerCover w ι) : RealPartChanges w A.atCenter := by
  intro y
  filter_upwards [(A.isOpen _).eventually_mem (A.covers y).choose_spec] with t ht
  exact A.overlap _ _ t (A.covers t).choose_spec ht

/-- A lift of each chosen potential may be in its own local embedding.
The change of potential still holds at every sufficiently near center. -/
theorem cover_lifts (A : KahlerCover w ι) :
    ∃ (m : Y → ℕ) (C : ∀ y, Y → Fin (m y) → ℂ) (P : ∀ y, (Fin (m y) → ℂ) → ℝ),
      (∀ y, AmbientEmbedding w y (C y)) ∧
      (∀ y, ∀ᶠ z in 𝓝 (C y y), AmbientPositive (P y) z) ∧
      RealPartChanges w (fun y t => P y (C y t)) ∧
      ∀ y, ∀ᶠ t in 𝓝 y, P y (C y t) = A.atCenter y t := by
  choose m C P hc hp he using fun y => A.strict _ y (A.covers y).choose_spec
  refine ⟨m, C, P, hc, hp, ?_, he⟩
  intro y
  filter_upwards [cover_changes A y, (he y).eventually_nhds] with t ht hyt
  obtain ⟨f, hf, h⟩ := ht
  refine ⟨f, hf, ?_⟩
  filter_upwards [he t, hyt, h] with u hu hyu heq
  exact (congrArg₂ (· - ·) hu hyu).trans heq

end MMPCheck.Projective
end
