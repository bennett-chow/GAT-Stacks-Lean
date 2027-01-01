import Continuation.SignatureDualMV.Native
import TauCeti.Algebra.Homology.HomologySequenceLemmas

/-! Quasi-isomorphism criteria for the original integration map and the full cochain sequence. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Manifold TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

/-- Integration of the original differential forms induces a bijection in every degree. -/
def IsDeRhamIso {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] : Prop :=
  ∀ k, Function.Bijective (deRhamHom (I := I) (M := M) k)

theorem quasiIso_deRhamCochainHom_iff {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] :
    QuasiIso (deRhamCochainHom I M) ↔ IsDeRhamIso I M := by
  constructor
  · intro h k
    rw [deRhamHom_eq_homologyMap]
    exact (ConcreteCategory.isIso_iff_bijective _).mp
      ((quasiIsoAt_iff_isIso_homologyMap _ k).mp (h.quasiIsoAt k))
  · intro h
    refine ⟨fun k => (quasiIsoAt_iff_isIso_homologyMap _ k).mpr ?_⟩
    have hk := h k
    rw [deRhamHom_eq_homologyMap] at hk
    exact (ConcreteCategory.isIso_iff_bijective _).mpr hk

private abbrev splitSequence (A B : CochainComplex (ModuleCat.{0} ℝ) ℕ) :
    ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (biprod.inl : A ⟶ A ⊞ B) (biprod.snd : A ⊞ B ⟶ B) biprod.inl_snd

/-- The map on the two ordered summands is a quasi-isomorphism when both components are. -/
theorem quasiIso_cochain_biprod_map {A B X Y : CochainComplex (ModuleCat.{0} ℝ) ℕ}
    (f : A ⟶ X) (g : B ⟶ Y) (hf : QuasiIso f) (hg : QuasiIso g) :
    QuasiIso (biprod.map f g) := by
  let φ : splitSequence A B ⟶ splitSequence X Y :=
    ShortComplex.homMk f (biprod.map f g) g (biprod.inl_map f g).symm (biprod.map_snd f g)
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂ φ
    (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact
    (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact hf hg

/-- Comparison to the full smooth cochain sequence on a two-open cover. Its first term is
controlled by composing with the exact small sequence and canceling small restriction. -/
theorem quasiIso_to_full_cochains_of_cover {E H M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M]
    [ChartedSpace H M] (U V : Opens M) (hUV : U ⊔ V = ⊤)
    {S : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ)} (hs : S.ShortExact)
    (φ : S ⟶ smoothMVFullCochainSequence I U V) (h₂ : QuasiIso φ.τ₂) (h₃ : QuasiIso φ.τ₃) :
    QuasiIso φ.τ₁ := by
  let ψ := smoothMVFullToSmallCochainSequence I U V
  have hψ₂ : QuasiIso ψ.τ₂ := quasiIso_of_isIso (𝟙 _)
  have hψ₃ : QuasiIso ψ.τ₃ := quasiIso_of_isIso (𝟙 _)
  have hc : QuasiIso (φ ≫ ψ).τ₁ := HomologicalComplex.HomologySequence.quasiIso_τ₁ (φ ≫ ψ)
    hs (smoothMVSmallCochainSequence_shortExact I U V)
    (quasiIso_comp φ.τ₂ ψ.τ₂ (hφ := h₂) (hφ' := hψ₂))
    (quasiIso_comp φ.τ₃ ψ.τ₃ (hφ := h₃) (hφ' := hψ₃))
  exact quasiIso_of_comp_right φ.τ₁ ψ.τ₁
    (hφ := quasiIso_smoothMVFullToSmallCochainSequence_τ₁ I U V hUV) (hφφ' := hc)

end IndexTheory.DeRham
