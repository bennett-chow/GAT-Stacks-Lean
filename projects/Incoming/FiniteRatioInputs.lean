/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu singular local charts.
-/
import AmbientCover
import AmbientAtlasSmooth
import HolomorphicLeftInverse
import GermSeries
import PositiveRatio

/-! # Finite tests in the given projective coordinates

The positivity test is in the actual embedding. Only the smooth real
germ is tested using a possibly redundant ambient presentation.
-/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace MMPCheck.Projective.FiniteRatioInput

variable {Y β ι : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]

/-- Two holomorphic maps at the center returning the correct values along
the variety. No rank condition is imposed in the normal directions. -/
def TwoMaps [Fintype ι] (w : Y → β → ℂ) (y : Y) (b : β) (C : Y → ι → ℂ) : Prop :=
  let Z := fun t => affineRatios b (w t)
  ∃ (F : ({i // i ≠ b} → ℂ) → ι → ℂ) (G : (ι → ℂ) → {i // i ≠ b} → ℂ),
    ContDiffAt ℂ ω F (Z y) ∧ ContDiffAt ℂ ω G (C y) ∧
    ∀ᶠ t in 𝓝 y, C t = F (Z t) ∧ Z t = G (C t)

/-- Check the strict potentials and the real parts of the transition
functions by finite projective coordinates on each domain. -/
def RatioCover (w : Y → β → ℂ) (U : ι → Set Y) (P : ι → Y → ℝ) : Prop :=
  (∀ j, IsOpen (U j)) ∧ (∀ y, ∃ j, y ∈ U j) ∧
  (∀ j y, y ∈ U j →
    ∃ b, w y b ≠ 0 ∧ ∃ (m : ℕ) (C : Y → Fin m → ℂ) (H : (Fin m → ℂ) → ℝ),
      TwoMaps w y b C ∧ (∀ᶠ z in 𝓝 (C y), AmbientPositive H z) ∧
      ∀ᶠ t in 𝓝 y, H (C t) = P j t) ∧
  ∀ i j y, y ∈ U i → y ∈ U j →
    ∃ b, w y b ≠ 0 ∧ ∃ H : ({k // k ≠ b} → ℂ) → ℂ,
      ContDiffAt ℂ ω H (affineRatios b (w y)) ∧
      ∀ᶠ t in 𝓝 y, P i t - P j t = (H (affineRatios b (w t))).re

/-- The cover, embedding and real smoothness tests at every projective
point, including singular centers. -/
def FiniteTests (Y ι : Type*) [TopologicalSpace Y] : Prop :=
  ∀ {d : ℕ} (f : Y → Projectivization ℂ (Fin (d + 1) → ℂ)), IsClosedEmbedding f →
    let w := fun t => (f t).rep
    (∀ (U : ι → Set Y) (P : ι → Y → ℝ), RatioCover w U P ↔
      ∃ A : KahlerCover w ι, A.domain = U ∧ A.potential = P) ∧
    ∀ (y : Y) (b : Fin (d + 1)), w y b ≠ 0 →
      (∀ (m : ℕ) (C : Y → Fin m → ℂ), AmbientEmbedding w y C ↔ TwoMaps w y b C) ∧
      (∀ p : Y → ℝ, AmbientSmoothGerm w y p ↔
        ∃ H : ({i // i ≠ b} → ℂ) → ℝ,
          (∀ᶠ z in 𝓝 (affineRatios b (w y)), ContDiffAt ℝ ∞ H z) ∧
          ∀ᶠ t in 𝓝 y, H (affineRatios b (w t)) = p t)

end MMPCheck.Projective.FiniteRatioInput
end
