import Continuation.SignatureDualMV.Middle

/-! Restriction to the two opens and the signed overlap on the actual dual sequence. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Manifold
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  (U V : Opens M)

local notation "D" => TauCeti.ChainComplex.linearYonedaFunctor (α := ℕ) ℝ (ModuleCat.of ℝ ℝ)

private theorem prefix_square {C : Type*} [Category C] {A B C₁ D₁ E₁ : C}
    (p : A ⟶ B) (r : B ⟶ C₁) (s : C₁ ⟶ D₁) (t : D₁ ⟶ E₁) (u : B ⟶ E₁) (v : A ⟶ E₁)
    (h : r ≫ s ≫ t = u) (hv : p ≫ u = v) : (p ≫ r) ≫ s ≫ t = v := by
  rw [Category.assoc, h, hv]

private theorem two_components {C : Type*} [Category C] [HasZeroMorphisms C]
    {A S T U V X Y : C} [HasBinaryBiproduct U V] (r : A ⟶ S) (s : S ⟶ T)
    (m : T ≅ U ⊞ V) (e₁ : U ≅ X) (e₂ : V ≅ Y) (p : T ⟶ X) (q : T ⟶ Y)
    (f : A ⟶ U) (g : A ⟶ V)
    (h₁ : m.hom ≫ biprod.fst = p ≫ e₁.inv) (h₂ : m.hom ≫ biprod.snd = q ≫ e₂.inv)
    (h₃ : r ≫ s ≫ p = f ≫ e₁.hom) (h₄ : r ≫ s ≫ q = g ≫ e₂.hom) :
    r ≫ s ≫ m.hom = biprod.lift f g := by
  apply biprod.hom_ext
  · simp only [Category.assoc, h₁, reassoc_of% h₃, Iso.hom_inv_id, Category.comp_id,
      biprod.lift_fst]
  · simp only [Category.assoc, h₂, reassoc_of% h₄, Iso.hom_inv_id, Category.comp_id,
      biprod.lift_snd]

private theorem signed_components {C : Type*} [Category C] [Preadditive C]
    {T U V W X Y Z : C} [HasBinaryBiproduct U V] (m : T ≅ U ⊞ V) (q : T ⟶ Z) (e : W ≅ Z)
    (e₁ : U ≅ X) (e₂ : V ≅ Y) (i : X ⟶ T) (j : Y ⟶ T) (a : X ⟶ Z) (b : Y ⟶ Z)
    (f : U ⟶ W) (g : V ⟶ W) (h₁ : biprod.inl ≫ m.inv = e₁.hom ≫ i)
    (h₂ : biprod.inr ≫ m.inv = e₂.hom ≫ j) (h₃ : i ≫ q = a) (h₄ : j ≫ q = -b)
    (h₅ : f ≫ e.hom = e₁.hom ≫ a) (h₆ : g ≫ e.hom = e₂.hom ≫ b) :
    m.inv ≫ q ≫ e.inv = biprod.desc f (-g) := by
  apply biprod.hom_ext'
  · calc
      _ = (e₁.hom ≫ (i ≫ q)) ≫ e.inv := by simp only [Category.assoc, reassoc_of% h₁]
      _ = f := by rw [h₃, ← h₅, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := (biprod.inl_desc _ _).symm
  · calc
      _ = (e₂.hom ≫ (j ≫ q)) ≫ e.inv := by simp only [Category.assoc, reassoc_of% h₂]
      _ = -g := by
        rw [h₄, Preadditive.comp_neg, ← h₆, Preadditive.neg_comp, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      _ = _ := (biprod.inr_desc _ _).symm

private theorem fullToDualLeft :
    smoothCochainRestrictToSmallDual I M (smvFamily U V) ≫ (smoothMVDualShortComplex I U V).f ≫
      (D).map (smoothMVInl I U V).op =
    smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : U → M) contMDiff_subtype_val ≫
      (smoothCochainDualComplexIso I U).hom := by
  have hs := congrArg (fun f => (D).map f.op) (smoothMVInl_sumTotal I U V)
  simp only [smoothMVSumTotal, op_comp, Functor.map_comp, Category.assoc] at hs
  exact prefix_square (smoothCochainDualComplexIso I M).hom
    ((D).map (smoothSmallChainInclusion I M (smvFamily U V)).op)
    ((D).map (smoothMVSumHom (I := I) U V).op) ((D).map (smoothMVInl I U V).op) _ _ hs
    (smoothCochainDualComplexIso_naturality (I := I) (J := I)
      (Subtype.val : U → M) contMDiff_subtype_val).symm

private theorem fullToDualRight :
    smoothCochainRestrictToSmallDual I M (smvFamily U V) ≫ (smoothMVDualShortComplex I U V).f ≫
      (D).map (smoothMVInr I U V).op =
    smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : V → M) contMDiff_subtype_val ≫
      (smoothCochainDualComplexIso I V).hom := by
  have hs := congrArg (fun f => (D).map f.op) (smoothMVInr_sumTotal I U V)
  simp only [smoothMVSumTotal, op_comp, Functor.map_comp, Category.assoc] at hs
  exact prefix_square (smoothCochainDualComplexIso I M).hom
    ((D).map (smoothSmallChainInclusion I M (smvFamily U V)).op)
    ((D).map (smoothMVSumHom (I := I) U V).op) ((D).map (smoothMVInr I U V).op) _ _ hs
    (smoothCochainDualComplexIso_naturality (I := I) (J := I)
      (Subtype.val : V → M) contMDiff_subtype_val).symm

/-- Restricting an original ambient cochain to small chains and then to the two opens
gives precisely its two open pullbacks. -/
theorem smoothMVDual_restrict_pair :
    smoothCochainRestrictToSmallDual I M (smvFamily U V) ≫ (smoothMVDualShortComplex I U V).f ≫
      (smoothMVDualMiddleIso I U V).hom =
    biprod.lift
      (smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : U → M) contMDiff_subtype_val)
      (smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : V → M) contMDiff_subtype_val) := by
  exact two_components (smoothCochainRestrictToSmallDual I M (smvFamily U V))
    (smoothMVDualShortComplex I U V).f (smoothMVDualMiddleIso I U V)
    (smoothCochainDualComplexIso I U) (smoothCochainDualComplexIso I V) _ _ _ _
    (smoothMVDualMiddleIso_hom_fst I U V) (smoothMVDualMiddleIso_hom_snd I U V)
    (fullToDualLeft I U V) (fullToDualRight I U V)

/-- Under the two cochain identifications, the second arrow is restriction from the left
open minus restriction from the right open. -/
theorem smoothMVDual_overlap_difference :
    (smoothMVDualMiddleIso I U V).inv ≫ (smoothMVDualShortComplex I U V).g ≫
      (smoothCochainDualComplexIso I (U ⊓ V : Opens M)).inv =
    biprod.desc
      (smoothCochainPullbackHom (I := I) (J := I) (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion inf_le_left))
      (-smoothCochainPullbackHom (I := I) (J := I) (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion inf_le_right)) := by
  have h₁ := congrArg (fun f => (D).map f.op) (smoothMVDifferenceHom_fst I U V)
  have h₂ := congrArg (fun f => (D).map f.op) (smoothMVDifferenceHom_snd I U V)
  simp only [op_comp, Functor.map_comp] at h₁
  simp only [op_comp, Functor.map_comp, op_neg, Functor.map_neg] at h₂
  exact signed_components (smoothMVDualMiddleIso I U V) (smoothMVDualShortComplex I U V).g
    (smoothCochainDualComplexIso I ↥(U ⊓ V))
    (smoothCochainDualComplexIso I U) (smoothCochainDualComplexIso I V)
    _ _ _ _ _ _ (smoothMVDualMiddleIso_inl_inv I U V) (smoothMVDualMiddleIso_inr_inv I U V)
    h₁ h₂
    (smoothCochainDualComplexIso_naturality (I := I) (J := I)
      (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _))
    (smoothCochainDualComplexIso_naturality (I := I) (J := I)
      (Opens.inclusion (inf_le_right : U ⊓ V ≤ V)) (contMDiff_inclusion _))

end IndexTheory.DeRham
