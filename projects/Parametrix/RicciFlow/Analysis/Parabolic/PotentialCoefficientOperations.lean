/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.PotentialExtension

/-! # Exact operations on locally smooth closed-slab scalar coefficients -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Parabolic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- Differences retain genuine local coefficient extensions through both faces. -/
theorem PotentialLocallySmoothOn.sub {Q R : ℝ → M → ℝ} {a b : ℝ}
    (hQ : PotentialLocallySmoothOn (I := I) Q a b)
    (hR : PotentialLocallySmoothOn (I := I) R a b) :
    PotentialLocallySmoothOn (I := I) (fun t x => Q t x - R t x) a b := by
  intro p hp
  obtain ⟨U, hU, q, hq, heq⟩ := hQ p hp
  obtain ⟨V, hV, r, hr, her⟩ := hR p hp
  refine ⟨U ∩ V, inter_mem hU hV, q - r,
    (hq.mono inter_subset_left).sub (hr.mono inter_subset_right), ?_⟩
  intro z hz hzs
  exact congrArg₂ (· - ·) (heq z hz.1 hzs) (her z hz.2 hzs)

/-- Reversal about any real constant retains both original coefficient faces. -/
theorem PotentialLocallySmoothOn.reverse {Q : ℝ → M → ℝ} {a b : ℝ}
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) (c : ℝ) :
    PotentialLocallySmoothOn (I := I) (fun r x => Q (c - r) x) (c - b) (c - a) := by
  let f : ℝ × M → ℝ × M := fun p => (c - p.1, p.2)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ f :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hmaps (p : ℝ × M) (hp : p ∈ Icc (c - b) (c - a) ×ˢ univ) :
      f p ∈ Icc a b ×ˢ univ :=
    ⟨⟨by dsimp [f]; linarith [hp.1.2], by dsimp [f]; linarith [hp.1.1]⟩, hp.2⟩
  intro p hp
  obtain ⟨U, hU, l, hl, he⟩ := hQ (f p) (hmaps p hp)
  exact ⟨f ⁻¹' U, hf.continuous.continuousAt.preimage_mem_nhds hU, l ∘ f,
    hl.comp hf.contMDiffOn (fun _ h => h), fun q hq hqs => he (f q) hq (hmaps q hqs)⟩

end RicciFlow.Analysis.Parabolic
