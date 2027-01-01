/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscRowValue
import OriginalDiscLogRatioSources

/-! # Values of the actual inverse rows on the model -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The same finite homogeneous family works at every point
and in arbitrary base and model coordinate charts. -/
def nativeDiscInverseValueContract : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β ι : Type*} [Fintype ι]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (w : ι → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ → Algebra.adjoin (ℬ 0) (Set.range w) = ⊤ →
    ∀ {M X : Scheme.{u}} [TopologicalSpace.NoetherianSpace X]
      (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : M ⟶ Proj ℬ),
      ∃ (L : Type u) (_ : Fintype L) (N : ℕ) (_ : 0 < N) (g : L → ι → A)
        (hg : ∀ r l, g r l ∈ 𝒜 N),
        (∀ t : X, (∃ O : X.Opens, t ∈ O ∧ IsIso (p ∣_ O)) ↔
          ∃ r l, t ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r l)) ∧
        ∀ (m : M) (ε : M.presheaf.stalk m →+* ℂ) [IsLocalHom ε]
          (b : β) (h : i (p m) ∈ Proj.basicOpen 𝒜 (v b))
          (k : ι) (h' : j m ∈ Proj.basicOpen ℬ (w k)),
          let F := fun r l => nativeDiscProjValue 𝒜 (p ≫ i) m ε (hv b) h (hg r l)
          let W := fun l => nativeDiscProjValue ℬ j m ε (hw k) h' (hw l)
          ((∃ O : X.Opens, p m ∈ O ∧ IsIso (p ∣_ O)) ↔ ∃ r l, F r l ≠ 0) ∧
            W k = 1 ∧ ∀ r l, F r l = F r k * W l

private lemma germ_principal_pull {M X : Scheme.{u}} (p : M ⟶ X)
    (m : M) {U : X.Opens} (d c : Γ(X, U)) (hm : p m ∈ X.basicOpen d) :
    M.presheaf.germ (p ⁻¹ᵁ X.basicOpen d) m hm
        (p.app (X.basicOpen d) (algebraMap Γ(X, U) Γ(X, X.basicOpen d) c)) =
      M.presheaf.germ (p ⁻¹ᵁ U) m (X.basicOpen_le d hm) (p.app U c) := by
  change M.presheaf.germ (p ⁻¹ᵁ X.basicOpen d) m hm
    (p.app (X.basicOpen d) (X.presheaf.map (homOfLE (X.basicOpen_le d)).op c)) = _
  rw [← p.germ_stalkMap_apply, X.presheaf.germ_res_apply, p.germ_stalkMap_apply]

/-- Evaluate on the original principal piece if active.
Change both coordinate charts and include every inactive row. -/
theorem native_disc_inverse_value : nativeDiscInverseValueContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β ι _ v hv w hw ha hb M X _ p i _ j
  obtain ⟨L, hl, a, l, d, hd, N, hN, g, hg, he, hr⟩ :=
    native_disc_global_inverse 𝒜 ℬ v hv w hw ha hb p i j
  refine ⟨L, hl, N, hN, g, hg, he, ?_⟩
  intro m ε _ b h k hk F W
  have ho (r u) : F r u ≠ 0 ↔ p m ∈ i ⁻¹ᵁ Proj.basicOpen 𝒜 (g r u) :=
    (native_disc_row_value 𝒜 (p ≫ i) m ε (hv b) h (hg r u) hN).1
  refine ⟨(he (p m)).trans (exists_congr fun r => exists_congr fun u => (ho r u).symm),
    ?_, ?_⟩
  · unfold W nativeDiscProjValue
    have h1 : Proj.awayToSection ℬ (w k) (Away.isLocalizationElem (hw k) (hw k)) = 1 :=
      (native_disc_proj_cover ℬ w hw hb).2.1 k
    rw [h1, map_one, map_one, map_one]
  intro r u
  obtain ⟨_, _, hu, hc⟩ := hr r
  by_cases hm : p m ∈ X.basicOpen (d r)
  · have hx : i (p m) ∈ Proj.basicOpen 𝒜 (v (a r)) := X.basicOpen_le _ hm
    have hy : j m ∈ Proj.basicOpen ℬ (w (l r)) := hd r hm
    let T := fun t => nativeDiscProjValue 𝒜 (p ≫ i) m ε (hv (a r)) hx (hg r t)
    let Y := fun t => nativeDiscProjValue ℬ j m ε (hw (l r)) hy (hw t)
    have ht (t) : T t = T (l r) * Y t := by
      have H := congrArg (M.presheaf.germ (p ⁻¹ᵁ X.basicOpen (d r)) m hm) (hc.2 t)
      simp only [map_mul, germ_principal_pull] at H
      rw [M.presheaf.germ_res_apply (homOfLE (hd r)) m
        (show m ∈ p ⁻¹ᵁ X.basicOpen (d r) from hm)] at H
      exact (congrArg ε H).trans (map_mul ε _ _)
    have hF (t) : F r t =
        nativeDiscProjValue 𝒜 (p ≫ i) m ε (hv b) h (hv (a r)) ^ N * T t :=
      (native_disc_row_value 𝒜 (p ≫ i) m ε (hv b) h (hg r t) hN).2 _ hx
    have hY : Y u = Y k * W u := by
      simpa only [pow_one] using
        (native_disc_row_value ℬ j m ε (hw (l r)) hy (hw u) Nat.one_pos).2 (hw k) hk
    rw [hF u, hF k, ht u, ht k, hY, mul_assoc, mul_assoc]
  have hz (t) : F r t = 0 := by
    by_contra hne
    exact hm (hu t ((ho r t).mp hne))
  rw [hz u, hz k, zero_mul]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_inverse_value))

end DifferentialGeometry.PDE.RicciFlow
end
