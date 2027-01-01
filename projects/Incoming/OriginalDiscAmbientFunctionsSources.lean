/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAmbientFunctions
import OriginalDiscTerminalLiftSources

/-! # Local ambient lift of a projective morphism -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

/-- Local holomorphic lift of the given morphism on the
source ambient chart. The equality is on one neighborhood
for all the target coordinates, on the actual resolved points. -/
def nativeDiscMorphismLiftContract : Prop :=
  ∀ {τ : Type*} {B : Type u} [CommRing B] [SetLike τ B] [AddSubgroupClass τ B]
    (ℬ : ℕ → τ) [GradedRing ℬ] {β γ : Type*} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1)
    (w : γ → B) (hw : ∀ j, w j ∈ ℬ 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {M X : Scheme.{u}} [IsIntegral X] (p : M ⟶ X)
      (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] (j : X ⟶ Proj ℬ),
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β) (o : γ), ContinuousAt m x →
      nativeDiscRegularPatch 𝒜 (p ≫ i) v hv m ε x b →
      (p ≫ j) (m x) ∈ Proj.basicOpen ℬ (w o) →
      let ψ := fun y (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      let ρ := fun y (l : {l : γ // l ≠ o}) => nativeDiscPatchEval ℬ (p ≫ j) m ε (w o)
        (Away.isLocalizationElem (hw o) (hw l)) y
      ∃ Λ : ({l : β // l ≠ b} → ℂ) → ({l : γ // l ≠ o} → ℂ),
        ∀ᶠ y in 𝓝 x, (p ≫ j) (m y) ∈ Proj.basicOpen ℬ (w o) ∧
          Λ (ψ y) = ρ y ∧ ContDiffAt ℂ ∞ Λ (ψ y)

private lemma ambient_germ_pull {M X Y : Scheme.{u}} (p : M ⟶ X) (i : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (h : V ≤ i ⁻¹ᵁ U) (m : M) (hm : p m ∈ V) (s : Γ(Y, U)) :
    M.presheaf.germ (p ⁻¹ᵁ V) m hm (p.app V (i.appLE U V h s)) =
      M.presheaf.germ ((p ≫ i) ⁻¹ᵁ U) m (h hm) ((p ≫ i).app U s) := by
  rw [← p.germ_stalkMap_apply]
  change p.stalkMap m (X.presheaf.germ V (p m) hm (i.appLE U V h s)) =
    M.presheaf.germ (p ⁻¹ᵁ i ⁻¹ᵁ U) m (h hm) (p.app _ (i.app U s))
  rw [← p.germ_stalkMap_apply]
  simp only [Scheme.Hom.appLE, CommRingCat.comp_apply, X.presheaf.germ_res_apply]

private lemma ambient_denominator {Y : Scheme.{u}} (U : Y.Opens) (hU : IsAffineOpen U)
    (y : Y) (hy : y ∈ U) (s : Γ(Y, U)) (hs : s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal) :
    y ∈ Y.basicOpen s := by
  rw [← PrimeSpectrum.mem_basicOpen, IsAffineOpen.primeIdealOf,
    ← hU.fromSpec_preimage_basicOpen] at hs
  let t : U := ⟨y, hy⟩
  change (U.toSpecΓ ≫ hU.fromSpec) t ∈ Y.basicOpen s at hs
  rw [hU.toSpecΓ_fromSpec] at hs
  exact hs

/-- Descend the actual coordinate functions through the source
embedding. Their denominators are units at the given point,
and finitely many such neighborhoods suffice for the target. -/
theorem native_disc_morphism_lift : nativeDiscMorphismLiftContract 𝒜 := by
  intro τ B _ _ _ ℬ _ β γ _ _ _ _ v hv w hw ha M X _ p i _ j E _ _ m ε _ x b o hm
    hpatch ht ψ ρ
  let U := Proj.basicOpen 𝒜 (v b)
  let W := Proj.basicOpen ℬ (w o)
  have hU := Proj.isAffineOpen_basicOpen 𝒜 (v b) (hv b) Nat.one_pos
  have hx : p (m x) ∈ i ⁻¹ᵁ U ⊓ j ⁻¹ᵁ W := ⟨hpatch.1.self_of_nhds, ht⟩
  obtain ⟨V, hV, hvx, hs⟩ := exists_isAffineOpen_mem_and_subset hx
  have e : V ≤ i ⁻¹ᵁ U := fun _ hy => (hs hy).1
  have e' : V ≤ j ⁻¹ᵁ W := fun _ hy => (hs hy).2
  have : Nonempty V := ⟨p (m x), hvx⟩
  have hnear : ∀ᶠ y in 𝓝 x, p (m y) ∈ V :=
    (p.continuous.continuousAt.comp hm).eventually (V.isOpen.eventually_mem hvx)
  have hext := native_disc_ambient_functions 𝒜 (p ≫ i) v hv ha m ε x b hpatch
  have hcoord (l : {l : γ // l ≠ o}) :
      ∃ F : ({l : β // l ≠ b} → ℂ) → ℂ,
        ∀ᶠ y in 𝓝 x, F (ψ y) = ρ y l ∧ ContDiffAt ℂ ∞ F (ψ y) := by
    let a := Proj.awayToSection ℬ (w o) (Away.isLocalizationElem (hw o) (hw l))
    obtain ⟨s, hden, t, hst⟩ := native_disc_stalk_ratios i U hU V e hV
      ⟨p (m x), hvx⟩ (i.stalkMap_surjective _) (j.appLE W V e' a)
    obtain ⟨F, hF, hsf⟩ := hext s
    obtain ⟨G, hG, htg⟩ := hext t
    have hd := ambient_denominator U hU _ (e hvx) s hden
    have hne : ∀ᶠ y in 𝓝 x, (p ≫ i) (m y) ∈ (Proj 𝒜).basicOpen s :=
      ((p ≫ i).continuous.continuousAt.comp hm).eventually
        (((Proj 𝒜).basicOpen s).isOpen.eventually_mem hd)
    refine ⟨fun z => G z / F z, ?_⟩
    filter_upwards [hnear, hsf, htg, hne] with y hy h₁ h₂ h₃
    have h4 : F (ψ y) ≠ 0 := by
      rw [h₁ (e hy), ← isUnit_iff_ne_zero, isUnit_map_iff,
        ← M.mem_basicOpen _ (m y) (show m y ∈ (p ≫ i) ⁻¹ᵁ U from e hy),
        ← Scheme.preimage_basicOpen]
      exact h₃
    refine ⟨?_, hG.contDiffAt.div hF.contDiffAt h4⟩
    have H := congrArg (M.presheaf.germ (p ⁻¹ᵁ V) (m y) hy) (congrArg (p.app V) hst)
    simp only [map_mul, ambient_germ_pull] at H
    rw [div_eq_iff h4, mul_comm, h₁ (e hy), h₂ (e hy)]
    have ht' : (p ≫ j) (m y) ∈ Proj.basicOpen ℬ (w o) := e' hy
    simp only [ρ, nativeDiscPatchEval, dite_eq_left ht']
    exact (congrArg (ε y) H).trans (map_mul (ε y) _ _)
  choose F hF using hcoord
  refine ⟨fun z l => F l z, ?_⟩
  filter_upwards [hnear, eventually_all.mpr hF] with y hy h
  exact ⟨e' hy, funext fun l => (h l).1, contDiffAt_pi.mpr fun l => (h l).2⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_morphism_lift))

end DifferentialGeometry.PDE.RicciFlow
end
