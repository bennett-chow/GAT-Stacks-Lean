import IndexTheory.DeRham.SmoothHomologyMayerVietoris
import IndexTheory.DeRham.SmoothContinuousDiffeomorph
import DifferentialGeometry.Topology.Homology.MayerVietoris
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! # Mayer–Vietoris step for the smooth-to-continuous homology comparison

The comparison from smooth singular chains to continuous singular chains maps the smooth
Mayer–Vietoris short exact sequence to the continuous small-chain one. Naturality of the connecting
maps and the five lemma show that bijectivity of the homology comparison on `U`, `V` and `U ⊓ V`
implies bijectivity on `U ⊔ V`. Both sequences are stated in universe `0`.
-/

noncomputable section

open Manifold CategoryTheory CategoryTheory.Limits TopologicalSpace Function AlgebraicTopology
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section HomologyBiprod

variable {A K L K' L' : ChainComplex (ModuleCat.{0} ℝ) ℕ}

/-- A chain map into a biproduct, built from a biproduct decomposition of the source and two
homology isomorphisms, is a homology isomorphism. -/
private theorem isIso_homologyMap_biprodLift (p₁ : A ⟶ K) (p₂ : A ⟶ L) (i₁ : K ⟶ A)
    (i₂ : L ⟶ A) (h₁ : i₁ ≫ p₁ = 𝟙 _) (h₂ : i₂ ≫ p₂ = 𝟙 _) (h₁₂ : i₁ ≫ p₂ = 0)
    (h₂₁ : i₂ ≫ p₁ = 0) (htot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _) (a : K ⟶ K') (b : L ⟶ L') (n : ℕ)
    [IsIso (HomologicalComplex.homologyMap a n)] [IsIso (HomologicalComplex.homologyMap b n)] :
    IsIso (HomologicalComplex.homologyMap (biprod.lift (p₁ ≫ a) (p₂ ≫ b)) n) := by
  have hfst : biprod.lift (p₁ ≫ a) (p₂ ≫ b) ≫ biprod.fst = p₁ ≫ a := biprod.lift_fst _ _
  have hsnd : biprod.lift (p₁ ≫ a) (p₂ ≫ b) ≫ biprod.snd = p₂ ≫ b := biprod.lift_snd _ _
  have hinl : i₁ ≫ biprod.lift (p₁ ≫ a) (p₂ ≫ b) = a ≫ biprod.inl := by
    apply biprod.hom_ext
    · rw [Category.assoc, hfst, ← Category.assoc, h₁, Category.id_comp, Category.assoc,
        biprod.inl_fst, Category.comp_id]
    · rw [Category.assoc, hsnd, ← Category.assoc, h₁₂, zero_comp, Category.assoc,
        biprod.inl_snd, comp_zero]
  have hinr : i₂ ≫ biprod.lift (p₁ ≫ a) (p₂ ≫ b) = b ≫ biprod.inr := by
    apply biprod.hom_ext
    · rw [Category.assoc, hfst, ← Category.assoc, h₂₁, zero_comp, Category.assoc,
        biprod.inr_fst, comp_zero]
    · rw [Category.assoc, hsnd, ← Category.assoc, h₂, Category.id_comp, Category.assoc,
        biprod.inr_snd, Category.comp_id]
  have e₁ : HomologicalComplex.homologyMap (biprod.lift (p₁ ≫ a) (p₂ ≫ b)) n ≫
      HomologicalComplex.homologyMap (biprod.fst : K' ⊞ L' ⟶ K') n ≫
        inv (HomologicalComplex.homologyMap a n) ≫ HomologicalComplex.homologyMap i₁ n =
      HomologicalComplex.homologyMap (p₁ ≫ i₁) n := by
    rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hfst,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, Category.assoc,
      IsIso.hom_inv_id_assoc]
  have e₂ : HomologicalComplex.homologyMap (biprod.lift (p₁ ≫ a) (p₂ ≫ b)) n ≫
      HomologicalComplex.homologyMap (biprod.snd : K' ⊞ L' ⟶ L') n ≫
        inv (HomologicalComplex.homologyMap b n) ≫ HomologicalComplex.homologyMap i₂ n =
      HomologicalComplex.homologyMap (p₂ ≫ i₂) n := by
    rw [← Category.assoc, ← HomologicalComplex.homologyMap_comp, hsnd,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp, Category.assoc,
      IsIso.hom_inv_id_assoc]
  have e₃ : (HomologicalComplex.homologyMap (biprod.fst : K' ⊞ L' ⟶ K') n ≫
        inv (HomologicalComplex.homologyMap a n) ≫ HomologicalComplex.homologyMap i₁ n) ≫
      HomologicalComplex.homologyMap (biprod.lift (p₁ ≫ a) (p₂ ≫ b)) n =
      HomologicalComplex.homologyMap (biprod.fst ≫ biprod.inl : K' ⊞ L' ⟶ K' ⊞ L') n := by
    rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp i₁, hinl,
      HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id_assoc,
      ← HomologicalComplex.homologyMap_comp]
  have e₄ : (HomologicalComplex.homologyMap (biprod.snd : K' ⊞ L' ⟶ L') n ≫
        inv (HomologicalComplex.homologyMap b n) ≫ HomologicalComplex.homologyMap i₂ n) ≫
      HomologicalComplex.homologyMap (biprod.lift (p₁ ≫ a) (p₂ ≫ b)) n =
      HomologicalComplex.homologyMap (biprod.snd ≫ biprod.inr : K' ⊞ L' ⟶ K' ⊞ L') n := by
    rw [Category.assoc, Category.assoc, ← HomologicalComplex.homologyMap_comp i₂, hinr,
      HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id_assoc,
      ← HomologicalComplex.homologyMap_comp]
  refine ⟨HomologicalComplex.homologyMap (biprod.fst : K' ⊞ L' ⟶ K') n ≫
      inv (HomologicalComplex.homologyMap a n) ≫ HomologicalComplex.homologyMap i₁ n +
    HomologicalComplex.homologyMap (biprod.snd : K' ⊞ L' ⟶ L') n ≫
      inv (HomologicalComplex.homologyMap b n) ≫ HomologicalComplex.homologyMap i₂ n, ?_, ?_⟩
  · rw [Preadditive.comp_add, e₁, e₂, ← HomologicalComplex.homologyMap_add, htot,
      HomologicalComplex.homologyMap_id]
  · rw [Preadditive.add_comp, e₃, e₄, ← HomologicalComplex.homologyMap_add, biprod.total,
      HomologicalComplex.homologyMap_id]

end HomologyBiprod

section Cover

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Chain-level naturality of the comparison under a smooth map. -/
private theorem smoothChainHom_comp_toSingular {N : Type} [TopologicalSpace N]
    [ChartedSpace H N] (f : M → N) (hf : ContMDiff I I ∞ f) :
    smoothChainHom f hf ≫ smoothToSingularChainMap (I := I) (M := N) =
      smoothToSingularChainMap (I := I) (M := M) ≫
        ((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact smoothToSingularChain_natural f hf k c

variable (U V : Opens M)

/-- The continuous Mayer–Vietoris short exact sequence of the cover `{U, V}` of `M`. -/
private abbrev contMV : ShortComplex (ChainComplex (ModuleCat.{0} ℝ) ℕ) :=
  DifferentialGeometry.Homology.subspaceSmallShortComplex (TopCat.of M) (U : Set M) (V : Set M)
    (ModuleCat.of ℝ (ULift.{0} ℝ))

/-- The continuous inclusion of small chains for the cover `{U, V}`. -/
private abbrev contSmall := DifferentialGeometry.Homology.smallChainMap (TopCat.of M)
  (DifferentialGeometry.Homology.twoSetFamily (TopCat.of M) (U : Set M) (V : Set M))
  (ModuleCat.of ℝ (ULift.{0} ℝ))

variable (I) in
/-- The comparison on `U`, with the continuous complex written as in the continuous
Mayer–Vietoris sequence. -/
private def cmpL : smoothChainComplex I U ⟶
    (TopCat.toSSet.obj (TopCat.of (U : Set M))).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)) :=
  smoothToSingularChainMap (I := I) (M := U)

variable (I) in
private def cmpR : smoothChainComplex I V ⟶
    (TopCat.toSSet.obj (TopCat.of (V : Set M))).chainComplex (ModuleCat.of ℝ (ULift.{0} ℝ)) :=
  smoothToSingularChainMap (I := I) (M := V)

variable (I) in
private def mvτ₁ : smoothChainComplex I (U ⊓ V : Opens M) ⟶ (contMV U V).X₁ :=
  smoothToSingularChainMap (I := I) (M := (U ⊓ V : Opens M))

variable (I) in
private def mvτ₂ : smoothMVMiddleComplex I U V ⟶ (contMV U V).X₂ :=
  biprod.lift (smoothMVFst I U V ≫ cmpL I U) (smoothMVSnd I U V ≫ cmpR I V)

private theorem mv_comm₁₂ : smoothMVDifferenceHom U V ≫ mvτ₂ I U V =
    mvτ₁ I U V ≫ (contMV U V).f := by
  have hfst : smoothMVDifferenceHom U V ≫ smoothMVFst I U V ≫
      smoothToSingularChainMap (I := I) (M := U) =
      smoothToSingularChainMap (I := I) (M := (U ⊓ V : Opens M)) ≫
        ((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).map (TopCat.ofHom (⟨Opens.inclusion
            (inf_le_left : U ⊓ V ≤ U), (contMDiff_inclusion (I := I) (n := ∞)
              (inf_le_left : U ⊓ V ≤ U)).continuous⟩ : C((U ⊓ V : Opens M), U))) := by
    rw [← Category.assoc, smoothMVDifferenceHom_fst, smoothChainHom_comp_toSingular]
  have hsnd : smoothMVDifferenceHom U V ≫ smoothMVSnd I U V ≫
      smoothToSingularChainMap (I := I) (M := V) =
      smoothToSingularChainMap (I := I) (M := (U ⊓ V : Opens M)) ≫
        (-((singularChainComplexFunctor (ModuleCat.{0} ℝ)).obj
          (ModuleCat.of ℝ (ULift.{0} ℝ))).map (TopCat.ofHom (⟨Opens.inclusion
            (inf_le_right : U ⊓ V ≤ V), (contMDiff_inclusion (I := I) (n := ∞)
              (inf_le_right : U ⊓ V ≤ V)).continuous⟩ : C((U ⊓ V : Opens M), V)))) := by
    rw [← Category.assoc, smoothMVDifferenceHom_snd, Preadditive.neg_comp,
      smoothChainHom_comp_toSingular, Preadditive.comp_neg]
  change smoothMVDifferenceHom U V ≫ mvτ₂ I U V = mvτ₁ I U V ≫ biprod.lift _ _
  apply biprod.hom_ext
  · rw [Category.assoc, Category.assoc, mvτ₂, biprod.lift_fst, biprod.lift_fst]
    exact hfst
  · rw [Category.assoc, Category.assoc, mvτ₂, biprod.lift_snd, biprod.lift_snd]
    exact hsnd

variable (I) in
private def mvτ₃ : smoothSmallChainComplex I M (smvFamily U V) ⟶ (contMV U V).X₃ :=
  (CokernelCofork.IsColimit.desc' (smoothMVShortComplex_shortExact (I := I) U V).gIsCokernel
    (mvτ₂ I U V ≫ (contMV U V).g) (by
      change smoothMVDifferenceHom U V ≫ mvτ₂ I U V ≫ (contMV U V).g = 0
      rw [← Category.assoc, mv_comm₁₂, Category.assoc, (contMV U V).zero, comp_zero])).1

private theorem mv_comm₂₃ : smoothMVSumHom U V ≫ mvτ₃ I U V =
    mvτ₂ I U V ≫ (contMV U V).g :=
  (CokernelCofork.IsColimit.desc' (smoothMVShortComplex_shortExact (I := I) U V).gIsCokernel
    (mvτ₂ I U V ≫ (contMV U V).g) _).2

variable (I) in
/-- The comparison as a morphism from the smooth to the continuous Mayer–Vietoris sequence. -/
private def mvφ : smoothMVShortComplex (I := I) U V ⟶ contMV U V where
  τ₁ := mvτ₁ I U V
  τ₂ := mvτ₂ I U V
  τ₃ := mvτ₃ I U V
  comm₁₂ := (mv_comm₁₂ U V).symm
  comm₂₃ := (mv_comm₂₃ U V).symm

/-- Through the continuous small chains, the comparison on `U` is the comparison on `M`. -/
private theorem cmpL_first_small :
    cmpL I U ≫ SSet.chainComplexMap (DifferentialGeometry.Homology.firstSubspaceToSmall
        (TopCat.of M) (U : Set M) (V : Set M)) (ModuleCat.of ℝ (ULift.{0} ℝ)) ≫ contSmall U V =
      smoothChainHom (Subtype.val : U → M) contMDiff_subtype_val ≫
        smoothToSingularChainMap (I := I) (M := M) :=
  (congrArg (fun g => cmpL I U ≫ g)
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).map_comp
      (DifferentialGeometry.Homology.firstSubspaceToSmall (TopCat.of M) (U : Set M) (V : Set M))
      (DifferentialGeometry.Homology.smallSingularSimplices (TopCat.of M)
        (DifferentialGeometry.Homology.twoSetFamily (TopCat.of M) (U : Set M)
          (V : Set M))).ι).symm).trans
    (smoothChainHom_comp_toSingular (Subtype.val : U → M) contMDiff_subtype_val).symm

private theorem cmpR_second_small :
    cmpR I V ≫ SSet.chainComplexMap (DifferentialGeometry.Homology.secondSubspaceToSmall
        (TopCat.of M) (U : Set M) (V : Set M)) (ModuleCat.of ℝ (ULift.{0} ℝ)) ≫ contSmall U V =
      smoothChainHom (Subtype.val : V → M) contMDiff_subtype_val ≫
        smoothToSingularChainMap (I := I) (M := M) :=
  (congrArg (fun g => cmpR I V ≫ g)
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℝ)).obj (ModuleCat.of ℝ (ULift.{0} ℝ))).map_comp
      (DifferentialGeometry.Homology.secondSubspaceToSmall (TopCat.of M) (U : Set M) (V : Set M))
      (DifferentialGeometry.Homology.smallSingularSimplices (TopCat.of M)
        (DifferentialGeometry.Homology.twoSetFamily (TopCat.of M) (U : Set M)
          (V : Set M))).ι).symm).trans
    (smoothChainHom_comp_toSingular (Subtype.val : V → M) contMDiff_subtype_val).symm

/-- The sum of the two ambient inclusions on the product complex. -/
private theorem smoothMVSumTotal_eq :
    smoothMVSumHom U V ≫ smoothSmallChainInclusion I M (smvFamily U V) =
      smoothMVFst I U V ≫ smoothChainHom (Subtype.val : U → M) contMDiff_subtype_val +
        smoothMVSnd I U V ≫ smoothChainHom (Subtype.val : V → M) contMDiff_subtype_val := by
  change smoothMVSumTotal U V = _
  rw [← Category.id_comp (smoothMVSumTotal U V),
    ← smoothMVFst_smoothMVInl_add_smoothMVSnd_smoothMVInr, Preadditive.add_comp,
    Category.assoc, Category.assoc, smoothMVInl_sumTotal, smoothMVInr_sumTotal]

/-- The third component of the comparison followed by the inclusion of continuous small chains
is the inclusion of smooth small chains followed by the comparison on `M`. -/
private theorem mvτ₃_comp_smallChainMap :
    mvτ₃ I U V ≫ contSmall U V =
      smoothSmallChainInclusion I M (smvFamily U V) ≫ smoothToSingularChainMap (I := I) (M := M) := by
  have : Epi (smoothMVSumHom (I := I) U V) :=
    (smoothMVShortComplex_shortExact (I := I) U V).epi_g
  rw [← cancel_epi (smoothMVSumHom (I := I) U V), ← Category.assoc, mv_comm₂₃,
    Category.assoc, ← Category.assoc (smoothMVSumHom U V), smoothMVSumTotal_eq]
  change mvτ₂ I U V ≫ biprod.desc _ _ ≫ contSmall U V = _
  rw [← Category.assoc, mvτ₂, biprod.lift_desc, Preadditive.add_comp, Preadditive.add_comp,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, cmpL_first_small,
    cmpR_second_small, Category.assoc, Category.assoc]

/-- **Mayer–Vietoris step for the comparison, cover form.** If the open sets `U` and `V` cover
`M` and the smooth-to-continuous homology comparison is bijective in every degree on `U`, on `V`
and on `U ⊓ V`, then it is bijective on `M`. -/
theorem smoothToSingularHomologyMap_bijective_of_sup_eq_top (hUV : U ⊔ V = ⊤)
    (hU : ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := U) k))
    (hV : ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := V) k))
    (hUV' : ∀ k, Function.Bijective
      (smoothToSingularHomologyMap (I := I) (M := (U ⊓ V : Opens M)) k)) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) := by
  have h₁ : QuasiIso (mvφ I U V).τ₁ := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (hUV' n)
  have h₂ : QuasiIso (mvφ I U V).τ₂ := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have : IsIso (HomologicalComplex.homologyMap (cmpL I U) n) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hU n)
    have : IsIso (HomologicalComplex.homologyMap (cmpR I V) n) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (hV n)
    exact isIso_homologyMap_biprodLift (smoothMVFst I U V) (smoothMVSnd I U V)
      (smoothMVInl I U V) (smoothMVInr I U V) (smoothMVInl_smoothMVFst I U V)
      (smoothMVInr_smoothMVSnd I U V) (smoothMVInl_smoothMVSnd I U V)
      (smoothMVInr_smoothMVFst I U V) (smoothMVFst_smoothMVInl_add_smoothMVSnd_smoothMVInr I U V)
      (cmpL I U) (cmpR I V) n
  have h₃ : QuasiIso (mvτ₃ I U V) :=
    HomologicalComplex.HomologySequence.quasiIso_τ₃ (mvφ I U V)
      (smoothMVShortComplex_shortExact (I := I) U V)
      (DifferentialGeometry.Homology.subspaceSmallShortExact (TopCat.of M) (U : Set M)
        (V : Set M) (ModuleCat.of ℝ (ULift.{0} ℝ))) h₁ h₂
  have hopen : ∀ b, IsOpen (DifferentialGeometry.Homology.twoSetFamily (TopCat.of M)
      (U : Set M) (V : Set M) b) := by
    intro b
    cases b
    · exact V.isOpen
    · exact U.isOpen
  have hcov : ∀ x : TopCat.of M, ∃ b, x ∈ DifferentialGeometry.Homology.twoSetFamily
      (TopCat.of M) (U : Set M) (V : Set M) b := by
    intro x
    have hx : x ∈ U ⊔ V := by
      rw [hUV]
      trivial
    rcases Opens.mem_sup.mp hx with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hct : QuasiIso (contSmall U V) :=
    DifferentialGeometry.Homology.quasiIso_smallChainMap _ _ _ hopen hcov
  have hsm : QuasiIso (smoothSmallChainInclusion I M (smvFamily U V)) :=
    quasiIso_smoothSmallChainInclusion (smvFamily U V) (smvFamily_isOpen U V)
      (smvFamily_cover U V hUV)
  have key : IsIso (HomologicalComplex.homologyMap (smoothSmallChainInclusion I M
      (smvFamily U V)) k ≫
        HomologicalComplex.homologyMap (smoothToSingularChainMap (I := I) (M := M)) k) := by
    rw [← HomologicalComplex.homologyMap_comp, ← mvτ₃_comp_smallChainMap,
      HomologicalComplex.homologyMap_comp]
    infer_instance
  have : IsIso (HomologicalComplex.homologyMap (smoothToSingularChainMap (I := I) (M := M)) k) :=
    IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap (smoothSmallChainInclusion I M
      (smvFamily U V)) k) _
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

end Cover

section Sup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- An open set `Z ≤ W` of `M` is diffeomorphic to its copy `Z'` inside the open submanifold
`W`. -/
private def opensCopyDiffeo {W Z : Opens M} (hZW : Z ≤ W) (Z' : Opens W)
    (hZ : ∀ p : W, p ∈ Z' ↔ (p : M) ∈ Z) : Z ≃ₘ⟮I, I⟯ Z' where
  toFun q := ⟨Opens.inclusion hZW q, (hZ _).mpr q.2⟩
  invFun p := ⟨(p : W), (hZ p).mp p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff Z' _).mp (contMDiff_inclusion hZW)
  contMDiff_invFun := by
    apply (ContMDiff.subtypeVal_comp_iff Z _).mp
    exact (contMDiff_subtype_val (I := I) (U := W)).comp
      (contMDiff_subtype_val (I := I) (U := Z'))

/-- An open set `Z` of `M`, seen as an open set of the open submanifold `W`. -/
private def opensCopy (W Z : Opens M) : Opens W :=
  ⟨Subtype.val ⁻¹' (Z : Set M), Z.isOpen.preimage continuous_subtype_val⟩

/-- **Mayer–Vietoris step for the comparison.** If the smooth-to-continuous homology comparison
is bijective in every degree on the open sets `U`, `V` and `U ⊓ V`, then it is bijective on
`U ⊔ V`. -/
theorem smoothToSingularHomologyMap_bijective_sup (U V : Opens M)
    (hU : ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := U) k))
    (hV : ∀ k, Function.Bijective (smoothToSingularHomologyMap (I := I) (M := V) k))
    (hUV : ∀ k, Function.Bijective
      (smoothToSingularHomologyMap (I := I) (M := (U ⊓ V : Opens M)) k)) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := (U ⊔ V : Opens M)) k) := by
  have hcov : opensCopy (U ⊔ V) U ⊔ opensCopy (U ⊔ V) V = ⊤ :=
    eq_top_iff.mpr fun p _ => Opens.mem_sup.mpr (Opens.mem_sup.mp p.2)
  refine smoothToSingularHomologyMap_bijective_of_sup_eq_top (opensCopy (U ⊔ V) U)
    (opensCopy (U ⊔ V) V) hcov (fun n => ?_) (fun n => ?_) (fun n => ?_) k
  · exact (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph
      (opensCopyDiffeo (I := I) (le_sup_left : U ≤ U ⊔ V) (opensCopy (U ⊔ V) U)
        fun _ => Iff.rfl) n).mp (hU n)
  · exact (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph
      (opensCopyDiffeo (I := I) (le_sup_right : V ≤ U ⊔ V) (opensCopy (U ⊔ V) V)
        fun _ => Iff.rfl) n).mp (hV n)
  · exact (smoothToSingularHomologyMap_bijective_iff_of_diffeomorph
      (opensCopyDiffeo (I := I) (inf_le_left.trans le_sup_left : U ⊓ V ≤ U ⊔ V)
        (opensCopy (U ⊔ V) U ⊓ opensCopy (U ⊔ V) V) fun _ => Iff.rfl) n).mp (hUV n)

end Sup

end IndexTheory.DeRham
