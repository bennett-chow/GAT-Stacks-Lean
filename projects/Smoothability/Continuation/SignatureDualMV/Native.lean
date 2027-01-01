import Continuation.SignatureDualMV.Squares

/-! Native smooth cochains and their comparison with the exact small-cochain sequence. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Manifold TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  (U V : Opens M)

/-- The literal pair of restrictions of ambient smooth cochains to the two opens. -/
def smoothMVCochainRestrictions : smoothCochainComplex I M ⟶
    smoothCochainComplex I U ⊞ smoothCochainComplex I V :=
  biprod.lift (smoothCochainPullbackHom (Subtype.val : U → M) contMDiff_subtype_val)
    (smoothCochainPullbackHom (Subtype.val : V → M) contMDiff_subtype_val)

/-- The signed difference of genuine cochain restrictions to the overlap. -/
def smoothMVCochainDifference :
    smoothCochainComplex I U ⊞ smoothCochainComplex I V ⟶ smoothCochainComplex I ↥(U ⊓ V) :=
  biprod.desc
    (smoothCochainPullbackHom (Opens.inclusion (inf_le_left : U ⊓ V ≤ U)) (contMDiff_inclusion _))
    (-smoothCochainPullbackHom (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
      (contMDiff_inclusion _))

private theorem tail_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    (S : ShortComplex C) {W : C} (h : S.X₃ ⟶ W) : S.f ≫ S.g ≫ h = 0 := by
  rw [← Category.assoc, S.zero, zero_comp]

private theorem head_zero {C : Type*} [Category C] [HasZeroMorphisms C]
    (S : ShortComplex C) {W : C} (h : W ⟶ S.X₁) : (h ≫ S.f) ≫ S.g = 0 := by
  rw [Category.assoc, S.zero, comp_zero]

/-- The small-dual first term, original cochains on each open, and original cochains on the
overlap, with left minus right as the second arrow. -/
def smoothMVSmallCochainSequence : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk ((smoothMVDualShortComplex I U V).f ≫ (smoothMVDualMiddleIso I U V).hom)
    (smoothMVCochainDifference I U V) (by
      rw [show smoothMVCochainDifference I U V = _ from
        (smoothMVDual_overlap_difference I U V).symm,
        Category.assoc, Iso.hom_inv_id_assoc]
      exact tail_zero (smoothMVDualShortComplex I U V) (smoothCochainDualComplexIso I ↥(U ⊓ V)).inv)

/-- Identification of the concrete signed cochain sequence with the dual chain sequence. -/
def smoothMVDualToSmallCochainIso :
    smoothMVDualShortComplex I U V ≅ smoothMVSmallCochainSequence I U V :=
  ShortComplex.isoMk (Iso.refl _) (smoothMVDualMiddleIso I U V)
    (smoothCochainDualComplexIso I ↥(U ⊓ V)).symm (by exact Category.id_comp _)
    (by
      change (smoothMVDualMiddleIso I U V).hom ≫ smoothMVCochainDifference I U V = _
      rw [show smoothMVCochainDifference I U V = _ from
        (smoothMVDual_overlap_difference I U V).symm,
        Iso.hom_inv_id_assoc]
      rfl)

theorem smoothMVSmallCochainSequence_shortExact : (smoothMVSmallCochainSequence I U V).ShortExact :=
  ShortComplex.shortExact_of_iso (smoothMVDualToSmallCochainIso I U V)
    (smoothMVDualShortComplex_shortExact I U V)

theorem smoothMVSmallCochainSequence_restrict :
    smoothCochainRestrictToSmallDual I M (smvFamily U V) ≫ (smoothMVSmallCochainSequence I U V).f =
      smoothMVCochainRestrictions I U V :=
  smoothMVDual_restrict_pair I U V

/-- The full smooth cochain sequence of restrictions and their signed difference. -/
def smoothMVFullCochainSequence : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (smoothMVCochainRestrictions I U V) (smoothMVCochainDifference I U V) (by
    change smoothMVCochainRestrictions I U V ≫ (smoothMVSmallCochainSequence I U V).g = 0
    rw [← smoothMVSmallCochainSequence_restrict]
    exact head_zero (smoothMVSmallCochainSequence I U V)
      (smoothCochainRestrictToSmallDual I M (smvFamily U V)))

/-- Restriction to small chains in the first term, identity on the original ordered pair
and on the original intersection. -/
def smoothMVFullToSmallCochainSequence :
    smoothMVFullCochainSequence I U V ⟶ smoothMVSmallCochainSequence I U V where
  τ₁ := smoothCochainRestrictToSmallDual I M (smvFamily U V)
  τ₂ := 𝟙 _
  τ₃ := 𝟙 _
  comm₁₂ := (smoothMVSmallCochainSequence_restrict I U V).trans
    (Category.comp_id (smoothMVCochainRestrictions I U V)).symm
  comm₂₃ := by
    change 𝟙 _ ≫ smoothMVCochainDifference I U V = smoothMVCochainDifference I U V ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

/-- When the two opens cover the ambient manifold, the first comparison is a quasi-isomorphism. -/
theorem quasiIso_smoothMVFullToSmallCochainSequence_τ₁ (hUV : U ⊔ V = ⊤) :
    QuasiIso (smoothMVFullToSmallCochainSequence I U V).τ₁ :=
  quasiIso_smoothCochainRestrictToSmallDual I M (smvFamily U V)
    (smvFamily_isOpen U V) (smvFamily_cover U V hUV)

end IndexTheory.DeRham
