/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import OpenEquations
import OriginalDiscClockWeightSources
import OriginalDiscLogRatioSources

/-! # Strict logarithmic weights for a prescribed isomorphism open -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry.PDE.RicciFlow Filter
open scoped Topology ContDiff

namespace MMPCheck.Projective

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Multiplication by a deletion equation in the normalized source chart. -/
def SpatialRowProduct : Prop :=
  ∀ {M : Scheme.{u}} (i : M ⟶ Proj 𝒜) (m : M) (ε : M.presheaf.stalk m →+* ℂ)
    {f : A} (hf : f ∈ 𝒜 1) (h : i m ∈ Proj.basicOpen 𝒜 f)
    {d n : ℕ} {a b : A} (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 n) (hab : a * b ∈ 𝒜 (d + n)),
    nativeDiscProjValue 𝒜 i m ε hf h hab =
      nativeDiscProjValue 𝒜 i m ε hf h ha * nativeDiscProjValue 𝒜 i m ε hf h hb

/-- The projective inverse rows retain their direction and have joint
nonvanishing locus exactly the prescribed open, including at primes. -/
def SpatialCutInverse : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype β] [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
      (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ) (V : X.Opens),
      (∀ t ∈ V, ∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) →
      ∃ (L : Type u) (_ : Fintype L) (N : ℕ) (_ : 0 < N) (g : L → ι → A)
        (hg : ∀ r l, g r l ∈ 𝒜 N),
        (∀ t : X, t ∈ V ↔ ∃ r l, t ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r l)) ∧
        ∀ (m : M) (ε : M.presheaf.stalk m →+* ℂ) [IsLocalHom ε]
          (b : β) (h : i (p m) ∈ Proj.basicOpen 𝒜 (v b))
          (k : ι) (h' : j m ∈ Proj.basicOpen ℬ (w k)),
          let F := fun r l => nativeDiscProjValue 𝒜 (p ≫ i) m ε (hv b) h (hg r l)
          let W := fun l => nativeDiscProjValue ℬ j m ε (hw k) h' (hw l)
          W k = 1 ∧ ∀ r l, F r l = F r k * W l

/-- A single logarithm on the full inverse image. The strict model
contribution is retained along with the ambient cost. -/
def SpatialStrictWeight : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype β] [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
      (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ) (V : X.Opens),
      (∀ t ∈ V, ∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) →
    ∀ {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
      nativeDiscLocalValues m ε →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c₀ c₁ : ℝ), 0 < c₀ → 0 < c₁ →
      ∃ (q : Y → ℝ) (κ c : ℝ), Continuous q ∧ 0 < κ ∧ 0 < c ∧
        (∀ y, 0 < q y ↔ p (m y) ∈ V) ∧
        let l := fun y => κ * Real.log (q y)
        (∀ s : ℝ, IsCompact {y | 0 < q y ∧ s ≤ l y}) ∧
        (∀ y, 0 < q y → l y ≤ 0) ∧
        ∀ (γ : E → Y) (x : E) (a : β) (k : ι) (P h : E → ℝ), 0 < q (γ x) →
          nativeDiscRegularPatch 𝒜 (p ≫ i) v hv (m ∘ γ) (fun z => ε (γ z)) x a →
          nativeDiscRegularPatch ℬ j w hw (m ∘ γ) (fun z => ε (γ z)) x k →
          let Z := nativeDiscPatchEval 𝒜 (p ≫ i) (m ∘ γ) (fun z => ε (γ z)) (v a)
          let W := nativeDiscPatchEval ℬ j (m ∘ γ) (fun z => ε (γ z)) (w k)
          let u := fun y => Real.log (∑ t, ‖W (Away.isLocalizationElem (hw k) (hw t)) y‖ ^ 2)
          let t := fun y => ∑ r, ‖Z (Away.isLocalizationElem (hv a) (hv r)) y‖ ^ 2
          (∀ ξ, c₁ * h ξ ≤ nativeDiscLevi u x ξ) →
          (∀ ξ, c₀ * nativeDiscLevi (Real.log ∘ t) x ξ ≤ nativeDiscLevi P x ξ) →
          ContDiffAt ℝ ∞ (l ∘ γ) x ∧
            ∀ ξ, c * h ξ ≤ nativeDiscLevi P x ξ + nativeDiscLevi (l ∘ γ) x ξ


end MMPCheck.Projective
end
