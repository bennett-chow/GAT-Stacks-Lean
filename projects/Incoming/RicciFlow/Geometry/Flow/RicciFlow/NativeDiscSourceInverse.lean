/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscVerticalLevi

/-! # Local inverse of the original source affine coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- Transfer the ordinary regular chart through the projection
only over its isomorphism open. Use the affine coordinates with
the constant slot deleted. -/
def nativeDiscSourceInverseContract : Prop :=
  ∀ {M X : Scheme.{u}} [IsIntegral M] (p : M ⟶ X) (i : X ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β), ContinuousAt m x →
      (∃ W : X.Opens, p (m x) ∈ W ∧ IsIso (p ∣_ W)) →
      nativeDiscRegularPatch 𝒜 (p ≫ i) v hv m ε x b →
      let ψ := fun y (l : {l : β // l ≠ b}) => nativeDiscPatchEval 𝒜 (p ≫ i) m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      ∀ (O : M.Opens) (h : m x ∈ O) (k : ℕ) (g : Fin k → Γ(M, O))
        (F : (Fin k → ℂ) → E),
        let Z := fun y (hy : m y ∈ O) l => ε y (M.presheaf.germ O (m y) hy (g l))
        DifferentiableAt ℂ F (Z x h) → (∀ᶠ y in 𝓝 x, ∀ hy : m y ∈ O, F (Z y hy) = y) →
        (∃ L : ({l : β // l ≠ b} → ℂ) → E, DifferentiableAt ℂ L (ψ x) ∧ L ∘ ψ =ᶠ[𝓝 x] id) ∧
          Function.Injective (fderiv ℂ ψ x)

private lemma iso_stalk_at {U V : Scheme.{u}} (f : U ⟶ V) [IsIso f] (x : U) :
    IsIso (f.stalkMap x) := by
  have : IsOpenImmersion f := IsOpenImmersion.of_isIso f
  infer_instance

private lemma original_iso {M X : Scheme.{u}} (p : M ⟶ X) (W : X.Opens)
    [IsIso (p ∣_ W)] (y : p ⁻¹ᵁ W) : IsIso (p.stalkMap y.val) :=
  (Arrow.isIso_iff_isIso_of_isIso (morphismRestrictStalkMap p W y).hom).mp
    (iso_stalk_at (p ∣_ W) y)

private lemma source_stalk {M X : Scheme.{u}} (p : M ⟶ X) (i : X ⟶ Proj 𝒜)
    [IsClosedImmersion i] (m : M) (h : ∃ W : X.Opens, p m ∈ W ∧ IsIso (p ∣_ W)) :
    Function.Surjective ((p ≫ i).stalkMap m) := by
  obtain ⟨W, hm, hW⟩ := h
  have : IsIso (p.stalkMap m) := @original_iso M X p W hW ⟨m, hm⟩
  rw [Scheme.Hom.stalkMap_comp]
  exact (ConcreteCategory.bijective_of_isIso (p.stalkMap m)).surjective.comp
    (i.stalkMap_surjective _)

/-- On the actual isomorphism open the stalk surjection is
local. Lift the chart coordinates after clearing denominators
there, omitting the constant slot from the outset. -/
theorem native_disc_source_inverse : nativeDiscSourceInverseContract 𝒜 := by
  intro M X _ p i _ β _ _ v hv ha E _ _ m ε _ x b hm hiso hpatch ψ O h k g F Z hF hZ
  let j := p ≫ i
  let U := Proj.basicOpen 𝒜 (v b)
  have hU := Proj.isAffineOpen_basicOpen 𝒜 (v b) (hv b) Nat.one_pos
  have hx : m x ∈ j ⁻¹ᵁ U ⊓ O := ⟨hpatch.1.self_of_nhds, h⟩
  obtain ⟨V, hV, hvx, hs⟩ := exists_isAffineOpen_mem_and_subset hx
  have e : V ≤ j ⁻¹ᵁ U := fun _ hy => (hs hy).1
  have e' : V ≤ O := fun _ hy => (hs hy).2
  have : Nonempty V := ⟨m x, hvx⟩
  have hnear : ∀ᶠ y in 𝓝 x, m y ∈ V := hm.eventually (V.isOpen.eventually_mem hvx)
  have hext := native_disc_ambient_functions 𝒜 j v hv ha m ε x b hpatch
  have hcoord (l : Fin k) :
      ∃ f : ({l : β // l ≠ b} → ℂ) → ℂ, DifferentiableAt ℂ f (ψ x) ∧
        ∀ᶠ y in 𝓝 x, ∀ hy : m y ∈ O, f (ψ y) = Z y hy l := by
    let a := M.presheaf.map (homOfLE e').op (g l)
    obtain ⟨s, hden, t, hst⟩ := native_disc_stalk_ratios j U hU V e hV
      ⟨m x, hvx⟩ (source_stalk 𝒜 p i _ hiso) a
    obtain ⟨H, hH, hsf⟩ := hext s
    obtain ⟨G, hG, htg⟩ := hext t
    have hd := ((native_disc_scheme_graph j).1 U hU ⟨j (m x), e hvx⟩ s).mpr hden
    have hne : ∀ᶠ y in 𝓝 x, j (m y) ∈ (Proj 𝒜).basicOpen s :=
      (j.continuous.continuousAt.comp hm).eventually
        (((Proj 𝒜).basicOpen s).isOpen.eventually_mem hd)
    have hd' : ∀ᶠ y in 𝓝 x, H (ψ y) ≠ 0 := by
      filter_upwards [hnear, hsf, hne] with y hy h₁ h₂
      have he : H (ψ y) = ε y (M.presheaf.germ (j ⁻¹ᵁ U) (m y) (e hy) (j.app U s)) :=
        h₁ (e hy)
      rw [he, ← isUnit_iff_ne_zero, isUnit_map_iff, ← M.mem_basicOpen,
        ← Scheme.preimage_basicOpen]
      exact h₂
    have hdiv : ContDiffAt ℂ ∞ (G / H) (ψ x) :=
      hG.contDiffAt.div hH.contDiffAt hd'.self_of_nhds
    refine ⟨G / H, hdiv.differentiableAt (by simp), ?_⟩
    filter_upwards [hnear, hsf, htg, hd'] with y hy h₁ h₂ h₃
    intro hy'
    have eq := congrArg (M.presheaf.germ V (m y) hy) hst
    simp only [Scheme.Hom.appLE, a, CommRingCat.comp_apply, map_mul,
      M.presheaf.germ_res_apply] at eq
    rw [Pi.div_apply, div_eq_iff h₃, mul_comm]
    exact (h₂ (e hy)).trans ((congrArg (ε y) eq).trans ((map_mul (ε y) _ _).trans
      (congrArg (fun z => z * Z y hy' l) (h₁ (e hy)).symm)))
  choose L hL he using hcoord
  let G := fun z l => L l z
  have heq : ∀ᶠ y in 𝓝 x, ∀ hy : m y ∈ O, G (ψ y) = Z y hy :=
    (eventually_all.mpr he).mono fun _ H hy => funext fun l => H l hy
  have hd : DifferentiableAt ℂ (F ∘ G) (ψ x) := by
    rw [← heq.self_of_nhds h] at hF
    exact hF.comp _ (differentiableAt_pi.mpr hL)
  have hi : (F ∘ G) ∘ ψ =ᶠ[𝓝 x] id := by
    filter_upwards [hnear, heq, hZ] with y hy h₁ h₂
    exact (congrArg F (h₁ (e' hy))).trans (h₂ (e' hy))
  refine ⟨⟨F ∘ G, hd, hi⟩, ?_⟩
  have hψ : ContDiffAt ℂ ∞ ψ x := contDiffAt_pi.mpr fun l => hpatch.2.2 l
  have hleft := hi.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x hd (hψ.differentiableAt (by simp)), fderiv_id] at hleft
  have hi' : Function.LeftInverse (fderiv ℂ (F ∘ G) (ψ x)) (fderiv ℂ ψ x) :=
    fun u => DFunLike.congr_fun hleft u
  exact hi'.injective

end DifferentialGeometry.PDE.RicciFlow
end
