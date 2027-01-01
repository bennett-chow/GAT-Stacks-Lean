/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.HeatPresentation

/-! # Spatial symmetries of the minimal positive heat evolution

Apply minimality to a fixed spatial pullback of the heat solution. Running
the same comparison with the inverse map gives equality on the entire slab.
-/
open Set Bamler MetricFlow
open scoped ENNReal
namespace BryantBlueprint
noncomputable section
universe u v
variable {X : Type u} [TopologicalSpace X] {J : Set ℝ} {F : MetricFlow.{v} J}
  {e : SliceCoordinates X F} {d : J → X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop}
  {L : ℝ → (X → ℝ) → X → ℝ}

private theorem HeatSolutionOn.comp_space {a b : ℝ} {φ : X → ℝ} {w : ℝ → X → ℝ}
    (hw : HeatSolutionOn sm L a b φ w) (T : X ≃ₜ X) (hs : ∀ u, sm u → sm (u ∘ T))
    (hL : ∀ r u, sm u → ∀ x, L r (u ∘ T) x = L r u (T x)) :
    HeatSolutionOn sm L a b (φ ∘ T) (fun r => w r ∘ T) := by
  refine ⟨hw.1.comp (continuous_fst.prodMk (T.continuous.comp continuous_snd)).continuousOn
    (fun z hz => ⟨hz.1, mem_univ _⟩), fun x => hw.2.1 (T x), ?_⟩
  intro r hr
  obtain ⟨hsm, hD⟩ := hw.2.2 r hr
  exact ⟨hs _ hsm, fun x => hL r _ hsm x ▸ hD (T x)⟩

/-- Commutation of actual kernel evolution and a symmetry of the generator.
Only the smooth compact data used in the source definition enter. -/
theorem IsGeometricPresentation.kernelEvolution_comp_symmetry
    (he : IsGeometricPresentation e d sm L) (T : X ≃ₜ X)
    (hs : ∀ u, sm u → sm (u ∘ T)) (hsi : ∀ u, sm u → sm (u ∘ T.symm))
    (hL : ∀ r u, sm u → ∀ x, L r (u ∘ T) x = L r u (T x))
    (hLi : ∀ r u, sm u → ∀ x, L r (u ∘ T.symm) x = L r u (T.symm x))
    (s t : J) (hst : s < t) (hJ : Icc (s : ℝ) t ⊆ J) {φ : X → ℝ}
    (hφ : sm φ) (hK : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x)
    {r : ℝ} (hr : r ∈ Icc (s : ℝ) t) (x : X) :
    kernelEvolutionIn e s (φ ∘ T) r x = kernelEvolutionIn e s φ r (T x) := by
  have hp := fun x => hn (T x)
  have hw := he.solves s t hst hJ φ hφ hK hn
  have hv := he.solves s t hst hJ _ (hs _ hφ) (hK.comp_homeomorph T) hp
  apply le_antisymm
  · exact he.minimal s t hst hJ _ (hs _ hφ) (hK.comp_homeomorph T) hp _
      (hw.comp_space T hs hL) (fun r _ y => kernelEvolutionIn_nonneg e s hn r (T y)) r hr x
  have hv' := hv.comp_space T.symm hsi hLi
  have hi : (φ ∘ T) ∘ T.symm = φ := funext fun y => congrArg φ (T.apply_symm_apply y)
  rw [hi] at hv'
  simpa only [Function.comp_apply, T.symm_apply_apply] using he.minimal s t hst hJ φ hφ hK hn _
    hv' (fun τ _ y => kernelEvolutionIn_nonneg e s hp τ (T.symm y)) r hr (T x)

end
end BryantBlueprint
