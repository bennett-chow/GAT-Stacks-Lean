/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAffineCoordinates
import OriginalDiscAmbientMarginSources

/-! # One refinement for both projective comparisons -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

/-- The model and ambient comparisons of the strict pole
and the immersion use a single refinement of the given charts.
The ambient potential uses ordinary affine coordinates. -/
def nativeDiscPairedAtlasContract : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (hw : ∀ j, w j ∈ ℬ 1)
    {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) (j : M ⟶ Proj ℬ),
    ∀ {X E : Type*} [TopologicalSpace X] [CompactSpace X]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (m : X → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ)
      [∀ y, IsLocalHom (ε y)] (T : X → OpenPartialHomeomorph X E)
      (U : X → Set E) (a : X → β) (k : X → ι)
      (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ) (A₀ : X → E → ℝ)
      (h : X → E → E →L[ℝ] E →L[ℝ] ℝ),
      (∀ p, ContinuousOn (h p) (U p) ∧ ∀ z ∈ U p, ∀ u, u ≠ 0 → 0 < h p z u u) →
      (∀ p, p ∈ (T p).source ∧ IsOpen (U p) ∧ U p ⊆ (T p).target ∧ T p p ∈ U p) →
      (∀ p q, ∀ x ∈ (T p).source, x ∈ (T q).source →
        DifferentiableAt ℂ (T q ∘ (T p).symm) (T p x)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) z (a p)) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch ℬ j w hw (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) z (k p)) →
      let Z := fun p z l => nativeDiscPatchEval 𝒜 i (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) (v (a p))
        (Away.isLocalizationElem (hv (a p)) (hv l)) z
      let W := fun p z l => nativeDiscPatchEval ℬ j (m ∘ (T p).symm)
        (fun y => ε ((T p).symm y)) (w (k p))
        (Away.isLocalizationElem (hw (k p)) (hw l)) z
      let D := fun p (y : β → ℂ) (l : {l : β // l ≠ a p}) => y l
      (∀ p, ∀ z ∈ U p, ContDiffAt ℝ 2 (P p) (D p (Z p z)) ∧
        ∀ u, nativeDiscLevi (P p ∘ D p ∘ Z p) z u = nativeDiscLevi (A₀ p) z u) →
      (∀ p, ∀ u, u ≠ 0 → 0 < nativeDiscLevi (P p) (D p (Z p (T p p))) u) →
      (∀ p, ∀ z ∈ U p, ∀ u, u ≠ 0 →
        0 < nativeDiscLevi (fun y => Real.log (∑ l, ‖W p y l‖ ^ 2)) z u) →
      ∃ (b : X → X) (V : X → Set E) (c₀ c₁ : ℝ), (Set.range b).Finite ∧ 0 < c₀ ∧
        0 < c₁ ∧ (∀ p, V p ⊆ U (b p)) ∧
        nativeDiscImmersionAtlas (T ∘ b) V (W ∘ b) (k ∘ b) ∧
        ∀ p, ∀ z ∈ V p, ∀ u,
          c₀ * nativeDiscLevi (fun y => Real.log (∑ l, ‖Z (b p) y l‖ ^ 2)) z u ≤
            nativeDiscLevi (A₀ (b p)) z u ∧
          c₁ * h (b p) z u u ≤ nativeDiscLevi (fun y => Real.log (∑ l, ‖W (b p) y l‖ ^ 2)) z u

/-- First select the ambient constant, then refine inside
those patches for the model. The ambient bound holds on
the whole first patch, so it survives the second choice. -/
theorem native_disc_paired_atlas : nativeDiscPairedAtlasContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ _ _ v hv w hw M i j X E _ _ _ _ _ m ε _ T U a k P A₀ h
    hh hu hd hZ hW Z W D hp hpa hpw
  have hcoord (p) (z) (hz : z ∈ U p) :=
    native_disc_affine_coordinates (a p) (P p) (Z p z) (hp p z hz).1
  obtain ⟨b, V, c₀, _, hc₀, hs⟩ :=
    native_disc_original_ambient 𝒜 i v hv m ε T U a (fun p => P p ∘ D p) A₀ hu hd hZ
      (fun p z hz => ⟨(hcoord p z hz).1, (hp p z hz).2⟩)
      (fun p => (hcoord p _ (hu p).2.2.2).2 (hpa p))
  have hi := fun p => (hs p).2.2.1
  obtain ⟨d, V', c₁, hf, hc₁, ht, him, h₁⟩ :=
    native_disc_uniform_projective ℬ j w hw m ε (T ∘ b) V (k ∘ b) (h ∘ b)
      (fun p => ⟨(hh _).1.mono (hi p), fun z hz => (hh _).2 z (hi p hz)⟩)
      (fun p => ⟨(hs p).1, (hs p).2.1, (hi p).trans (hu _).2.2.1, (hs p).2.2.2.1⟩)
      (fun p q => hd (b p) (b q)) (fun p z hz => hW (b p) z (hi p hz))
      (fun p => hpw _ _ (hi p (hs p).2.2.2.1))
  have hb : (range (b ∘ d)).Finite := (hf.image b).subset (by
    rintro _ ⟨x, rfl⟩
    exact ⟨d x, mem_range_self x, rfl⟩)
  refine ⟨b ∘ d, V', c₀, c₁, hb, hc₀, hc₁, fun p => (ht p).trans (hi _), him, ?_⟩
  intro p z hz u
  exact ⟨(hs (d p)).2.2.2.2 z (ht p hz) u, h₁ p z hz u⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_paired_atlas))

end DifferentialGeometry.PDE.RicciFlow
end
