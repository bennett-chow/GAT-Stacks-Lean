/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import AmbientAtlasOverlap
import AmbientAtlasLevi

/-! # A strict potential in the prescribed affine chart -/

noncomputable section
open Filter Set Topology DifferentialGeometry.PDE.RicciFlow
open scoped ContDiff

namespace MMPCheck.Projective

variable {Y β : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]

/-- The ambient strictness test in real Ricci-flow normalization. -/
def AmbientPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : E → ℝ) (x : E) : Prop :=
  ContDiffAt ℝ ∞ P x ∧ ∀ v, v ≠ 0 → 0 < nativeDiscLevi P x v

/-- Change the ambient embedding while preserving the original germ on the
variety, including any singular points in that germ. -/
theorem change_ambient_chart {w : Y → β → ℂ} (hw : RatioPatches w)
    {y : Y} {b : β} (hb : w y b ≠ 0) {ι : Type*} [Fintype ι]
    (C : Y → ι → ℂ) (P : (ι → ℂ) → ℝ) (hc : AmbientEmbedding w y C)
    (hp : ∀ᶠ x in 𝓝 (C y), AmbientPositive P x) :
    let Z := fun t => affineRatios b (w t)
    ∃ Q : ({i // i ≠ b} → ℂ) → ℝ, (∀ᶠ t in 𝓝 y, Q (Z t) = P (C t)) ∧
      ∀ᶠ z in 𝓝 (Z y), AmbientPositive Q z := by
  intro Z
  obtain ⟨F, G, hF, hG, he⟩ := embedding_lifts hw hb hc
  let A := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : {i // i ≠ b} => ℂ)).symm
  let R := A ∘ ((id : ({i // i ≠ b} → ℂ) → _) - (G ∘ F))
  refine ⟨fun z => P (F z) + ‖R z‖ ^ 2, ?_, ?_⟩
  · filter_upwards [he] with t ht
    have hz : R (Z t) = 0 := by
      change A (Z t - G (F (Z t))) = 0
      rw [← ht.1, ← ht.2, sub_self, map_zero]
    rw [hz, ← ht.1, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  have h : ∀ᶠ x in 𝓝 (F (Z y)), ContDiffAt ℂ ω G x ∧ AmbientPositive P x := by
    rw [← he.self_of_nhds.1]
    exact (hG.eventually (by simp)).and hp
  filter_upwards [hF.eventually (by simp), hF.continuousAt.eventually h] with z hf ha
  exact ambient_correction_strict A hf ha.1 ha.2.1 ha.2.2

/-- The original local potential system yields strict potentials for any
choice of nonvanishing denominator. The potential germ is retained at
every center and every transition is in the chart of the second center. -/
theorem ratio_potentials {w : Y → β → ℂ} (hw : RatioPatches w)
    (a : Y → β) (ha : ∀ y, w y (a y) ≠ 0) {m : Y → ℕ}
    (C : ∀ y, Y → Fin (m y) → ℂ) (P : ∀ y, (Fin (m y) → ℂ) → ℝ)
    (hc : ∀ y, AmbientEmbedding w y (C y))
    (hp : ∀ y, ∀ᶠ x in 𝓝 (C y y), AmbientPositive (P y) x)
    (hr : RealPartChanges w (fun y t => P y (C y t))) :
    let Z := fun y t => affineRatios (a y) (w t)
    ∃ Q : ∀ y, ({i // i ≠ a y} → ℂ) → ℝ,
      (∀ y, ∀ᶠ t in 𝓝 y, Q y (Z y t) = P y (C y t)) ∧
      ∀ y, ∃ U ∈ 𝓝 (Z y y), (∀ z ∈ U, AmbientPositive (Q y) z) ∧
        ∀ t, w t (a y) ≠ 0 → Z y t ∈ U →
          ∃ G : ({i // i ≠ a t} → ℂ) → ℂ, ContDiffAt ℂ 2 G (Z t t) ∧
            ∃ B ∈ 𝓝 (Z t t), ∀ u, w u (a t) ≠ 0 → Z t u ∈ B →
              Q t (Z t u) - Q y (Z y u) = (G (Z t u)).re := by
  intro Z
  choose Q he hq using fun y => change_ambient_chart hw (ha y) (C y) (P y) (hc y) (hp y)
  refine ⟨Q, he, ?_⟩
  intro y
  obtain ⟨U, hu, -, hU⟩ := ratio_overlap hw a ha hr Q he y
  refine ⟨U ∩ {z | AmbientPositive (Q y) z}, inter_mem hu (hq y), fun _ hz => hz.2, ?_⟩
  intro t ht hz
  obtain ⟨G, hG, hB⟩ := hU t ht hz.1
  exact ⟨G, hG.of_le le_top, hB⟩

end MMPCheck.Projective
end
