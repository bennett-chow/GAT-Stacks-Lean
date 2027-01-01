import Continuation.SignatureDeRhamMV.Forms

/-! Exactness of the native de Rham complex sequence for two open sets. -/
noncomputable section
open Manifold CategoryTheory CategoryTheory.Limits DifferentialGeometry.DifferentialForm
open TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] (U V : Opens M)

private theorem zero_from_squares {C : Type*} [Category C] [HasZeroMorphisms C]
    {A B D : C} {S : ShortComplex C} (f : A ⟶ B) (g : B ⟶ D)
    (a : A ⟶ S.X₁) (b : B ⟶ S.X₂) (d : D ⟶ S.X₃) (hd : Mono d)
    (hf : f ≫ b = a ≫ S.f) (hg : g ≫ d = b ≫ S.g) : f ≫ g = 0 := by
  let := hd
  apply (cancel_mono d).mp
  rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, S.zero, comp_zero, zero_comp]

/-- The native complex of forms on the union, the ordered pair, and the intersection. -/
def formMVShortComplex : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (formMVRestrictions I U V) (formMVDifference I U V) (zero_from_squares
    (S := TauCeti.mayerVietorisShortComplex I U V) _ _ (deRhamComplexIso I ↥(U ⊔ V)).hom
    (biprod.map (deRhamComplexIso I U).hom (deRhamComplexIso I V).hom)
    (deRhamComplexIso I ↥(U ⊓ V)).hom
    (inferInstanceAs (Mono (deRhamComplexIso I ↥(U ⊓ V)).hom)) (formMVRestrictions_square I U V)
    (formMVDifference_square I U V))

/-- The component identifications preserve both actual restrictions, including the minus sign. -/
def formMVShortComplexIso :
    formMVShortComplex I U V ≅ TauCeti.mayerVietorisShortComplex I U V :=
  ShortComplex.isoMk (deRhamComplexIso I ↥(U ⊔ V))
    (biprod.mapIso (deRhamComplexIso I U) (deRhamComplexIso I V))
    (deRhamComplexIso I ↥(U ⊓ V)) (formMVRestrictions_square I U V).symm
    (formMVDifference_square I U V).symm

/-- Genuine short exactness on the three native cochain complexes. -/
theorem formMVShortComplex_shortExact [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] :
    (formMVShortComplex I U V).ShortExact :=
  ShortComplex.shortExact_of_iso (formMVShortComplexIso I U V).symm
    (TauCeti.mayerVietorisShortComplex_shortExact (I := I) U V)
end IndexTheory.DeRham
