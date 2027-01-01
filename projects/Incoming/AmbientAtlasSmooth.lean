/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming proof.
-/
import AmbientAtlasGerms

/-! # Smooth functions in a full normalized projective chart -/

noncomputable section
open Filter Set Topology
open scoped ContDiff

namespace MMPCheck.Projective

variable {Y β : Type*} [TopologicalSpace Y] [Fintype β] [DecidableEq β]

/-- A smooth germ on the variety may be given in any local embedding. -/
def AmbientSmoothGerm (w : Y → β → ℂ) (y : Y) (p : Y → ℝ) : Prop :=
  ∃ (m : ℕ) (C : Y → Fin m → ℂ) (P : (Fin m → ℂ) → ℝ), AmbientEmbedding w y C ∧
    (∀ᶠ x in 𝓝 (C y), ContDiffAt ℝ ∞ P x) ∧ ∀ᶠ t in 𝓝 y, P (C t) = p t

/-- The frame test keeps the entry equal to one. The ambient representative
constructed here is independent of that entry. -/
theorem smooth_in_full_chart {w : Y → β → ℂ} (hw : RatioPatches w)
    {b : β} {y : Y} (hb : w y b ≠ 0) {p : Y → ℝ} (hp : AmbientSmoothGerm w y p) :
    let Z := fun t i => (w t b)⁻¹ * w t i
    ∃ H : (β → ℂ) → ℝ, ∀ᶠ x in 𝓝 (Z y), ContDiffAt ℝ ∞ H x ∧
      ∀ t, w t b ≠ 0 → Z t = x → H x = p t := by
  intro Z
  obtain ⟨m, C, P, hc, hs, hr⟩ := hp
  obtain ⟨F, _G, hF, -, he⟩ := embedding_lifts hw hb hc
  let D := fun (x : β → ℂ) (i : {i // i ≠ b}) => x i.val
  have hd : ContDiff ℂ ω D := contDiff_pi.mpr fun i => contDiff_apply ℂ ℂ i.val
  have h : ∀ᶠ x in 𝓝 (F (D (Z y))), ContDiffAt ℝ ∞ P x := by
    have hx : C y = F (D (Z y)) := he.self_of_nhds.1
    rw [← hx]
    exact hs
  have hF' : ContDiffAt ℂ ω F (D (Z y)) := hF
  have ha : ContDiffAt ℂ ω (F ∘ D) (Z y) := hF'.comp (Z y) hd.contDiffAt
  have hval : ∀ᶠ t in 𝓝 y, P (F (D (Z t))) = p t := by
    filter_upwards [he, hr] with t ht hpt
    have hx : C t = F (D (Z t)) := ht.1
    rw [← hx, hpt]
  obtain ⟨U, hu, hU⟩ := ratio_neighborhood hw hb hval
  refine ⟨P ∘ (F ∘ D), ?_⟩
  have hh : ∀ᶠ x in 𝓝 (Z y), D x ∈ U := hd.continuous.continuousAt.eventually hu
  filter_upwards [ha.eventually (by simp), ha.continuousAt.eventually h, hh] with x hx hpx hux
  refine ⟨hpx.comp x ((hx.of_le le_top).restrict_scalars ℝ), ?_⟩
  intro t ht htx
  subst x
  exact hU t ht hux

end MMPCheck.Projective
end
