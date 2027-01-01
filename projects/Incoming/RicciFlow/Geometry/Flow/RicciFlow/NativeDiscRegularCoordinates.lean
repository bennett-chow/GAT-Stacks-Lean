/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscNormalizedLevi

/-! # Ambient realization of ordinary regular coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

universe u
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Filter
open scoped _root_.Topology ContDiff

/-- Realize a physical chart in the ambient space of a closed
embedding from any finite system of local regular functions
giving its coordinates up to a differentiable change of chart. -/
def nativeDiscRegularCoordinatesContract : Prop :=
  ∀ {M : Scheme.{u}} [IsIntegral M] (i : M ⟶ Proj 𝒜) [IsClosedImmersion i]
    {β : Type*} [Fintype β] [DecidableEq β] (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
      (m : E → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (x : E) (b : β), ContinuousAt m x → nativeDiscRegularPatch 𝒜 i v hv m ε x b →
      let W := fun y l => nativeDiscPatchEval 𝒜 i m ε (v b)
        (Away.isLocalizationElem (hv b) (hv l)) y
      ∀ (O : M.Opens) (h : m x ∈ O) (k : ℕ) (g : Fin k → Γ(M, O))
        (F : (Fin k → ℂ) → E),
        let Z := fun y (hy : m y ∈ O) l => ε y (M.presheaf.germ O (m y) hy (g l))
        DifferentiableAt ℂ F (Z x h) → (∀ᶠ y in 𝓝 x, ∀ hy : m y ∈ O, F (Z y hy) = y) →
        ∃ L : (β → ℂ) → E, DifferentiableAt ℂ L (W x) ∧ L ∘ W =ᶠ[𝓝 x] id

private lemma coordinate_open {Y : Scheme.{u}} (U : Y.Opens) (hU : IsAffineOpen U)
    (y : Y) (hy : y ∈ U) (s : Γ(Y, U)) (hs : s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal) :
    y ∈ Y.basicOpen s := by
  rw [← PrimeSpectrum.mem_basicOpen, IsAffineOpen.primeIdealOf,
    ← hU.fromSpec_preimage_basicOpen] at hs
  let t : U := ⟨y, hy⟩
  change (U.toSpecΓ ≫ hU.fromSpec) t ∈ Y.basicOpen s at hs
  rw [hU.toSpecΓ_fromSpec] at hs
  exact hs

/-- Shrink the original coordinate domain only at the given
point. Lift its regular functions simultaneously, then apply
the given coordinate change to their ambient extensions. -/
theorem native_disc_regular_coordinates : nativeDiscRegularCoordinatesContract 𝒜 := by
  intro M _ i _ β _ _ v hv ha E _ _ m ε _ x b hm hpatch W O h k g F Z hF hZ
  let U := Proj.basicOpen 𝒜 (v b)
  have hU := Proj.isAffineOpen_basicOpen 𝒜 (v b) (hv b) Nat.one_pos
  have hx : m x ∈ i ⁻¹ᵁ U ⊓ O := ⟨hpatch.1.self_of_nhds, h⟩
  obtain ⟨V, hV, hvx, hs⟩ := exists_isAffineOpen_mem_and_subset hx
  have e : V ≤ i ⁻¹ᵁ U := fun _ hy => (hs hy).1
  have e' : V ≤ O := fun _ hy => (hs hy).2
  have : Nonempty V := ⟨m x, hvx⟩
  have hnear : ∀ᶠ y in 𝓝 x, m y ∈ V := hm.eventually (V.isOpen.eventually_mem hvx)
  let D : (β → ℂ) →L[ℂ] ({l : β // l ≠ b} → ℂ) :=
    ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj l.val
  have hext := native_disc_ambient_functions 𝒜 i v hv ha m ε x b hpatch
  have hcoord (l : Fin k) :
      ∃ f : (β → ℂ) → ℂ, DifferentiableAt ℂ f (W x) ∧
        ∀ᶠ y in 𝓝 x, ∀ hy : m y ∈ O, f (W y) = Z y hy l := by
    let a := M.presheaf.map (homOfLE e').op (g l)
    obtain ⟨s, hden, t, hst⟩ := native_disc_stalk_ratios i U hU V e hV
      ⟨m x, hvx⟩ (i.stalkMap_surjective _) a
    obtain ⟨H, hH, hsf⟩ := hext s
    obtain ⟨G, hG, htg⟩ := hext t
    have hd := coordinate_open U hU _ (e hvx) s hden
    have hne : ∀ᶠ y in 𝓝 x, i (m y) ∈ (Proj 𝒜).basicOpen s :=
      (i.continuous.continuousAt.comp hm).eventually
        (((Proj 𝒜).basicOpen s).isOpen.eventually_mem hd)
    have hd' : ∀ᶠ y in 𝓝 x, H (D (W y)) ≠ 0 := by
      filter_upwards [hnear, hsf, hne] with y hy h₁ h₂
      have he : H (D (W y)) = ε y (M.presheaf.germ (i ⁻¹ᵁ U) (m y) (e hy) (i.app U s)) :=
        h₁ (e hy)
      rw [he, ← isUnit_iff_ne_zero, isUnit_map_iff, ← M.mem_basicOpen,
        ← Scheme.preimage_basicOpen]
      exact h₂
    have hdiv : ContDiffAt ℂ ∞ (G / H) (D (W x)) :=
      hG.contDiffAt.div hH.contDiffAt hd'.self_of_nhds
    refine ⟨fun z => G (D z) / H (D z),
      (hdiv.differentiableAt (by simp)).comp (W x) D.differentiableAt, ?_⟩
    filter_upwards [hnear, hsf, htg, hd'] with y hy h₁ h₂ h₃
    intro hy'
    have eq := congrArg (M.presheaf.germ V (m y) hy) hst
    simp only [Scheme.Hom.appLE, a, CommRingCat.comp_apply, map_mul,
      M.presheaf.germ_res_apply] at eq
    rw [div_eq_iff h₃, mul_comm]
    exact (h₂ (e hy)).trans ((congrArg (ε y) eq).trans ((map_mul (ε y) _ _).trans
      (congrArg (fun z => z * Z y hy' l) (h₁ (e hy)).symm)))
  choose L hL he using hcoord
  let G := fun z l => L l z
  have heq : ∀ᶠ y in 𝓝 x, ∀ hy : m y ∈ O, G (W y) = Z y hy :=
    (eventually_all.mpr he).mono fun _ H hy => funext fun l => H l hy
  refine ⟨F ∘ G, ?_, ?_⟩
  · rw [← heq.self_of_nhds h] at hF
    exact hF.comp _ (differentiableAt_pi.mpr hL)
  filter_upwards [hnear, heq, hZ] with y hy h₁ h₂
  exact (congrArg F (h₁ (e' hy))).trans (h₂ (e' hy))

end DifferentialGeometry.PDE.RicciFlow
end
