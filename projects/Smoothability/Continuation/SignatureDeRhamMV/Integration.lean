import Continuation.SignatureDeRhamMV.Ambient
import Continuation.SignatureDualMV.Native

/-! Integration commutes with both arrows of the original open-cover sequences. -/
noncomputable section
open Manifold CategoryTheory CategoryTheory.Limits DifferentialGeometry.DifferentialForm
open TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] (U V : Opens M)

private theorem prefixedPair {C : Type*} [Category C] [HasZeroMorphisms C] [HasBinaryBiproducts C]
    {A W B D A' W' B' D' : C} (r : A ⟶ W) (s : W ⟶ B) (t : W ⟶ D)
    (r' : A' ⟶ W') (s' : W' ⟶ B') (t' : W' ⟶ D') (u : A' ⟶ B') (v : A' ⟶ D')
    (a : A ⟶ A') (w : W ⟶ W') (b : B ⟶ B') (d : D ⟶ D') (hr : r ≫ w = a ≫ r')
    (hs : s ≫ b = w ≫ s') (ht : t ≫ d = w ≫ t') (hu : r' ≫ s' = u) (hv : r' ≫ t' = v) :
    a ≫ biprod.lift u v = (r ≫ biprod.lift s t) ≫ biprod.map b d := by
  subst u
  subst v
  apply biprod.hom_ext <;> simp [hs, ht, reassoc_of% hr]

private theorem signedPair {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {A B D X Y Z : C} (f : A ⟶ D) (g : B ⟶ D) (f' : X ⟶ Z) (g' : Y ⟶ Z)
    (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ Z) (hf : f ≫ d = a ≫ f') (hg : g ≫ d = b ≫ g') :
    biprod.map a b ≫ biprod.desc f' (-g') = biprod.desc f (-g) ≫ d := by
  apply biprod.hom_ext' <;> simp [hf, hg]

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem smoothRestriction_comp (W T : Opens M) (hT : T ≤ W) :
    smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : W → M) contMDiff_subtype_val ≫
      smoothCochainPullbackHom (Opens.inclusion hT) (contMDiff_inclusion hT) =
    smoothCochainPullbackHom (Subtype.val : T → M) contMDiff_subtype_val := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro f
  funext σ
  exact congrArg f (SmoothSimplex.ext fun _ => rfl)

/-- The actual simplex integral in each component, with the ordered pair on the middle term. -/
def formMVIntegrationToFull :
    formMVAmbientShortComplex I U V ⟶ smoothMVFullCochainSequence I U V where
  τ₁ := deRhamCochainHom I M
  τ₂ := biprod.map (deRhamCochainHom I U) (deRhamCochainHom I V)
  τ₃ := deRhamCochainHom I ↥(U ⊓ V)
  comm₁₂ := prefixedPair _ _ _ _ _ _ _ _ _ _ _ _
    (deRhamCochainHom_naturality (I := I) (J := I) _ contMDiff_subtype_val)
    (deRhamCochainHom_naturality (I := I) (J := I) _ (contMDiff_inclusion le_sup_left))
    (deRhamCochainHom_naturality (I := I) (J := I) _ (contMDiff_inclusion le_sup_right))
    (smoothRestriction_comp I _ _ le_sup_left) (smoothRestriction_comp I _ _ le_sup_right)
  comm₂₃ := signedPair _ _ _ _ _ _ _
    (deRhamCochainHom_naturality (I := I) (J := I) _ (contMDiff_inclusion inf_le_left))
    (deRhamCochainHom_naturality (I := I) (J := I) _ (contMDiff_inclusion inf_le_right))
end IndexTheory.DeRham
