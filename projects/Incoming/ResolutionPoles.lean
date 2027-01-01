/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application of Peng Lu's projective pole construction.
-/
import OriginalDiscClockAtlasSources
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointambient

/-! # Comparison poles on the isomorphism open

Refine the charts of the initial background by the neighborhoods on
which its ambient potentials are strictly plurisubharmonic. The same
background identity holds on the restricted charts. Semipositivity of
the terminal form then suffices for every interior time.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {σ τ : Type*} {A B : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    {β ι : Type*} [Fintype β] [DecidableEq β] [Finite ι]
    {M X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]

local notation "II" => 𝓘(ℝ, E)

/-- The source projective germs and the restriction of their glued form
give the comparison poles for the affine segment ending at B₁. -/
theorem resolution_poles (𝒜 : ℕ → σ) [GradedRing 𝒜] (ℬ : ℕ → τ) [GradedRing ℬ]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (hw : ∀ k, w k ∈ ℬ 1)
    (had : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤)
    (hbw : Algebra.adjoin (ℬ 0) (Set.range w) = ⊤)
    (p₀ : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ)
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
    (Ω : TopologicalSpace.Opens Y) (hs : nativeDiscPointSections E m ε)
    (hΩ : ∀ y, y ∈ Ω ↔ ∃ O : X.Opens, p₀ (m y) ∈ O ∧ IsIso (p₀ ∣_ O))
    (hn : Nonempty Ω) (c : Y → OpenPartialHomeomorph Y E)
    (a : Y → β) (P : ∀ p, ({l : β // l ≠ a p} → ℂ) → ℝ)
    (hc₀ : ∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y ∧ p ∈ (c p).source)
    (hP : nativeDiscPointGerms 𝒜 (p₀ ≫ i) v hv m ε a P)
    (U : Y → Set E) (hU : ∀ p, IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p)
    (C₀ : Form E Y 2)
    (h₀ : nativeDiscPointBackground c U (fun p => P p ∘ fun z (l : {l : β // l ≠ a p}) =>
      nativeDiscPatchEval 𝒜 (p₀ ≫ i) (m ∘ (c p).symm) (fun y => ε ((c p).symm y))
        (v (a p)) (Away.isLocalizationElem (hv (a p)) (hv l)) z) C₀)
    (B₁ : Form E Ω 2) (T : ℝ) (hT : 0 < T)
    (hend : ∀ x : Ω, ∀ u : TangentSpace II x, 0 ≤ B₁ x ![u, J x u]) :
    let B₀ := DifferentialForm.pullback (Subtype.val : Ω → Y) contMDiff_subtype_val C₀
    let χ := T⁻¹ • (B₁ - B₀)
    ∀ r ∈ Ioo 0 T, ∃ L : C^∞⟮II, Ω; ℝ⟯, (∀ z : ℝ, IsCompact {x | z ≤ L x}) ∧
      (∀ x, L x ≤ 0) ∧ ∀ x, ∀ u : TangentSpace II x, let e := ![u, J x u]
        0 ≤ B₀ x e + r * χ x e + manifoldDdc J L L.contMDiff x e := by
  let := Fintype.ofFinite ι
  intro B₀ χ
  have he : B₀ + T • χ = B₁ := by
    dsimp only [χ]
    rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul, add_sub_cancel]
  have ht (x : Ω) (u : TangentSpace II x) :
      0 ≤ B₀ x ![u, J x u] + T * χ x ![u, J x u] := by
    change 0 ≤ (B₀ + T • χ) x ![u, J x u]
    rw [he]
    exact hend x u
  obtain ⟨W, ho, hvW, _⟩ :=
    native_disc_marking_pointambient 𝒜 (p₀ ≫ i) v hv m ε a P c hs hc₀ hP
  let V := fun p => U p ∩ W p
  have hV (p : Y) : p ∈ (c p).source ∧ IsOpen (V p) ∧ V p ⊆ (c p).target ∧ c p p ∈ V p :=
    ⟨(hc₀ p).2, (hU p).1.inter (ho p).1, fun _ hz => (hU p).2.1 hz.1,
      ⟨(hU p).2.2, (ho p).2.2⟩⟩
  obtain ⟨_, _, _, _, _, poles⟩ :=
    native_disc_iso_pole 𝒜 ℬ v hv w hw had hbw p₀ i j m ε Ω hs.1 hΩ hn B₀ χ T ht
      c V a P (fun p => (hc₀ p).1) hV
      (fun p z hz => (native_disc_marking_pointpatch 𝒜 (p₀ ≫ i) v hv E m ε hs
        (c p) (hc₀ p).1 z ((ho p).2.1 hz.2) (a p) (hvW p z hz.2).1).1)
      (fun p z hz => (hvW p z hz.2).2.1.of_le (by simp))
      (fun p => (hvW p _ (ho p).2.2).2.2.1)
      (fun p z hz => h₀.2.2 Ω hn p z ⟨hz.1.1, hz.2⟩)
  intro r hr
  obtain ⟨L, _, hL⟩ := poles r hr
  exact ⟨L, hL⟩

end MMPCheck
end
