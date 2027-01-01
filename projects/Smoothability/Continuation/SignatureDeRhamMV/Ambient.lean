import Continuation.SignatureDeRhamMV.Exact
import Continuation.SignatureSmoothGlobal.Manifold

/-! The form sequence with the full ambient manifold as its first term. -/
noncomputable section
open Manifold CategoryTheory CategoryTheory.Limits DifferentialGeometry.DifferentialForm
open TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] (U V : Opens M)

private def precomposeFirst {C : Type*} [Category C] [HasZeroMorphisms C]
    {A : C} (S : ShortComplex C) (f : A ⟶ S.X₁) : ShortComplex C :=
  ShortComplex.mk (f ≫ S.f) S.g (by rw [Category.assoc, S.zero, comp_zero])

private def precomposeFirstIso {C : Type*} [Category C] [HasZeroMorphisms C]
    {A : C} (S : ShortComplex C) (f : A ⟶ S.X₁) (h : IsIso f) : precomposeFirst S f ≅ S := by
  let e : A ≅ S.X₁ := @asIso C _ A S.X₁ f h
  exact ShortComplex.isoMk e (Iso.refl _) (Iso.refl _)
    (by exact (Category.comp_id _).symm)
    (by exact (Category.id_comp _).trans (Category.comp_id _).symm)

/-- Restriction from the ambient manifold factors canonically through the actual open union. -/
def formMVAmbientShortComplex : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  precomposeFirst (formMVShortComplex I U V)
    (pullbackCochainMap (Subtype.val : ↥(U ⊔ V) → M) contMDiff_subtype_val)

private def pinnedTopIso : TauCeti.deRhamComplex I M ≅ TauCeti.deRhamComplex I (⊤ : Opens M) where
  hom := TauCeti.deRhamComplex.map (Subtype.val : (⊤ : Opens M) → M) contMDiff_subtype_val
  inv := TauCeti.deRhamComplex.map (topDiffeomorph (M := M) I).symm
    (topDiffeomorph (M := M) I).symm.contMDiff
  hom_inv_id := by
    rw [← TauCeti.deRhamComplex.map_comp]
    exact TauCeti.deRhamComplex.map_id
  inv_hom_id := by
    rw [← TauCeti.deRhamComplex.map_comp]
    exact TauCeti.deRhamComplex.map_id

/-- The literal ambient-to-open pullback is an isomorphism when that open is the entire manifold. -/
theorem isIso_formPullback_of_eq_top (W : Opens M) (hW : W = ⊤) :
    IsIso (pullbackCochainMap (IM := I) (IN := I) (Subtype.val : W → M) contMDiff_subtype_val) := by
  subst W
  let e := deRhamComplexIso I M ≪≫ pinnedTopIso I ≪≫ (deRhamComplexIso I (⊤ : Opens M)).symm
  have h : pullbackCochainMap (IM := I) (IN := I) (Subtype.val : (⊤ : Opens M) → M)
      contMDiff_subtype_val = e.hom := by
    apply (cancel_mono (deRhamComplexIso I (⊤ : Opens M)).hom).mp
    rw [deRhamComplexIso_pullback]
    simp [e, pinnedTopIso]
  rw [h]
  infer_instance

/-- The ambient form sequence is short exact when the two opens cover the ambient manifold. -/
theorem formMVAmbientShortComplex_shortExact [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] (hUV : U ⊔ V = ⊤) : (formMVAmbientShortComplex I U V).ShortExact := by
  let e := precomposeFirstIso (formMVShortComplex I U V)
    (pullbackCochainMap (IM := I) (IN := I) (Subtype.val : ↥(U ⊔ V) → M) contMDiff_subtype_val)
    (isIso_formPullback_of_eq_top I _ hUV)
  exact ShortComplex.shortExact_of_iso e.symm (formMVShortComplex_shortExact I U V)

end IndexTheory.DeRham
