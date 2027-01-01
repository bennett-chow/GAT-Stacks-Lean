import IndexTheory.DeRham.SmoothContinuousSimplex
import IndexTheory.DeRham.SmoothSingularHomology
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # Smooth chains in the continuous singular chain complex

Forgetting smoothness gives an injective map in every chain degree into Mathlib's continuous
singular chain complex. It commutes with boundary and smooth pushforwards and therefore induces
a natural map on homology. The coefficients are `ULift ℝ` to accommodate the universe of the
manifold. No homology equivalence is asserted here.
-/

noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

section Chains

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The coefficient-one continuous singular chain of a smooth simplex. -/
def SmoothSimplex.toSingularChain {k : ℕ} (σ : SmoothSimplex I M k) :
    ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
      (ModuleCat.of ℝ (ULift.{u} ℝ))).X k :=
  (TopCat.toSSet.obj (TopCat.of M)).ιChainComplex
    (R := ModuleCat.of ℝ (ULift.{u} ℝ)) σ.toSingularSimplex (ULift.up 1)

/-- Forgetting smoothness preserves the alternating-face boundary of a simplex. -/
theorem SmoothSimplex.toSingularChain_boundary {k : ℕ}
    (σ : SmoothSimplex I M (k + 1)) :
    ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
        (ModuleCat.of ℝ (ULift.{u} ℝ))).d (k + 1) k σ.toSingularChain =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) • (σ.face i).toSingularChain := by
  let X := TopCat.toSSet.obj (TopCat.of M)
  let R := ModuleCat.of ℝ (ULift.{u} ℝ)
  let ev : (R ⟶ (X.chainComplex R).X k) →+ (X.chainComplex R).X k :=
    { toFun := fun f => f (ULift.up 1)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h := congrArg ev (X.ιChainComplex_d (R := R) σ.toSingularSimplex)
  refine h.trans ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  change (-1 : ℤ) ^ i.val •
    X.ιChainComplex (R := R) (X.δ i σ.toSingularSimplex) (ULift.up 1) = _
  rw [← SmoothSimplex.toSingularSimplex_face]
  rw [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rfl

/-- The linear inclusion of smooth chains in the continuous singular chain group. -/
def smoothToSingularChain (k : ℕ) :
    SmoothChain I M k →ₗ[ℝ]
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
        (ModuleCat.of ℝ (ULift.{u} ℝ))).X k :=
  Finsupp.linearCombination ℝ SmoothSimplex.toSingularChain

@[simp] theorem smoothToSingularChain_single (k : ℕ) (σ : SmoothSimplex I M k) (a : ℝ) :
    smoothToSingularChain k (Finsupp.single σ a) = a • σ.toSingularChain :=
  Finsupp.linearCombination_single ℝ a σ

private def singularChainFinsuppIso (k : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
      (ModuleCat.of ℝ (ULift.{u} ℝ))).X k ≅
        ModuleCat.of ℝ
          ((TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋k⦌) →₀ ULift.{u} ℝ) :=
  ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan
    (ModuleCat.of ℝ (ULift.{u} ℝ)) k).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit ℝ (ULift.{u} ℝ)
        ((TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋k⦌)))

private def singularChainRepr (k : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
      (ModuleCat.of ℝ (ULift.{u} ℝ))).X k ≃ₗ[ℝ]
        ((TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋k⦌) →₀ ℝ) :=
  (singularChainFinsuppIso (M := M) k).toLinearEquiv.trans
    (Finsupp.mapRange.linearEquiv ULift.moduleEquiv)

private theorem singularChainRepr_simplex {k : ℕ} (σ : SmoothSimplex I M k) :
    singularChainRepr k σ.toSingularChain = Finsupp.single σ.toSingularSimplex 1 := by
  have h := CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
    ((TopCat.toSSet.obj (TopCat.of M)).isColimitChainComplexXCofan
      (ModuleCat.of ℝ (ULift.{u} ℝ)) k)
    (ModuleCat.finsuppCoconeIsColimit ℝ (ULift.{u} ℝ)
      ((TopCat.toSSet.obj (TopCat.of M)).obj (Opposite.op ⦋k⦌))) ⟨σ.toSingularSimplex⟩
  have he : (singularChainFinsuppIso k).hom σ.toSingularChain =
      Finsupp.single σ.toSingularSimplex (ULift.up 1) :=
    congrArg (fun f => f (ULift.up 1)) h
  change Finsupp.mapRange ULift.down (by rfl)
    ((singularChainFinsuppIso k).hom σ.toSingularChain) = _
  rw [he, Finsupp.mapRange_single]

private theorem singularChainRepr_smoothToSingularChain (k : ℕ) (c : SmoothChain I M k) :
    singularChainRepr k (smoothToSingularChain k c) =
      Finsupp.mapDomain SmoothSimplex.toSingularSimplex c := by
  have h : (singularChainRepr k).toLinearMap.comp
      (smoothToSingularChain (I := I) (M := M) k) =
        Finsupp.lmapDomain ℝ ℝ SmoothSimplex.toSingularSimplex := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, smoothToSingularChain_single, map_smul]
    change a • singularChainRepr k σ.toSingularChain = _
    rw [singularChainRepr_simplex]
    change a • Finsupp.single σ.toSingularSimplex 1 =
      Finsupp.mapDomain SmoothSimplex.toSingularSimplex (Finsupp.single σ a)
    rw [Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact LinearMap.congr_fun h c

/-- Forgetting smoothness is injective on chains, in every degree including zero. -/
theorem smoothToSingularChain_injective (k : ℕ) :
    Function.Injective (smoothToSingularChain (I := I) (M := M) k) := by
  intro c d h
  have he := congrArg (singularChainRepr k) h
  rw [singularChainRepr_smoothToSingularChain, singularChainRepr_smoothToSingularChain] at he
  exact Finsupp.mapDomain_injective SmoothSimplex.toSingularSimplex_injective he

/-- The inclusion of smooth chains commutes with the chain differentials. -/
theorem smoothToSingularChain_boundary (k : ℕ) :
    (((TopCat.toSSet.obj (TopCat.of M)).chainComplex
      (ModuleCat.of ℝ (ULift.{u} ℝ))).d (k + 1) k).hom.comp
        (smoothToSingularChain (I := I) (M := M) (k + 1)) =
      (smoothToSingularChain k).comp (smoothBoundary k) := by
  apply Finsupp.lhom_ext
  intro σ a
  rw [LinearMap.comp_apply, LinearMap.comp_apply, smoothToSingularChain_single,
    map_smul, smoothBoundary_single, map_smul, SmoothSimplex.toSingularChain_boundary]
  congr 1
  rw [simplexBoundary, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smoothToSingularChain_single, one_smul]

/-- The chain map from smooth chains to Mathlib's continuous singular chain complex. -/
def smoothToSingularChainMap : smoothChainComplex I M ⟶
    ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of M) where
  f k := ModuleCat.ofHom (smoothToSingularChain k)
  comm' i j hij := by
    have hi : j + 1 = i := hij
    subst i
    rw [smoothChainComplex_d]
    apply ModuleCat.hom_ext
    exact smoothToSingularChain_boundary j

@[simp] theorem smoothToSingularChainMap_f (k : ℕ) :
    (smoothToSingularChainMap (I := I) (M := M)).f k =
      ModuleCat.ofHom (smoothToSingularChain k) := rfl

/-- The induced map from smooth singular homology to continuous singular homology. -/
def smoothToSingularHomologyMap (k : ℕ) :
    smoothSingularHomology I M k →ₗ[ℝ]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of M)) :=
  (HomologicalComplex.homologyMap (smoothToSingularChainMap (I := I) (M := M)) k).hom

/-- The homology comparison sends a smooth cycle to its underlying continuous chain class. -/
theorem smoothToSingularHomologyMap_homologyι (k : ℕ) (z : smoothCycles I M k) :
    ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
        (ModuleCat.of ℝ (ULift.{u} ℝ))).homologyι k
          (smoothToSingularHomologyMap k (smoothCycleClass k z)) =
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
        (ModuleCat.of ℝ (ULift.{u} ℝ))).pOpcycles k (smoothToSingularChain k z.val) := by
  have h := congrArg (fun f => f (smoothCycleClass k z))
    (HomologicalComplex.homologyι_naturality
      (smoothToSingularChainMap (I := I) (M := M)) k)
  change _ = (HomologicalComplex.opcyclesMap smoothToSingularChainMap k)
    ((smoothChainComplex I M).homologyι k (smoothCycleClass k z)) at h
  rw [smoothCycleClass_homologyι] at h
  refine h.trans ?_
  exact congrArg (fun f => f z.val)
    (HomologicalComplex.p_opcyclesMap (smoothToSingularChainMap (I := I) (M := M)) k)

section Naturality

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type u} [TopologicalSpace N] [ChartedSpace G N]

/-- The continuous singular chain associated to a simplex respects smooth pushforward. -/
theorem SmoothSimplex.toSingularChain_pushforward {k : ℕ} (σ : SmoothSimplex I M k)
    (f : M → N) (hf : ContMDiff I J ∞ f) :
    (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).map
        (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))).f k σ.toSingularChain =
      (σ.pushforward f hf).toSingularChain := by
  have h := congrArg (fun g : ModuleCat.of ℝ (ULift.{u} ℝ) ⟶
      ((TopCat.toSSet.obj (TopCat.of N)).chainComplex
        (ModuleCat.of ℝ (ULift.{u} ℝ))).X k => g (ULift.up 1))
    (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj (TopCat.of M))
      (TopCat.toSSet.obj (TopCat.of N))
      (TopCat.toSSet.map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))))
      (ModuleCat.of ℝ (ULift.{u} ℝ)) σ.toSingularSimplex)
  exact h

/-- Forgetting smoothness commutes with pushforward of chains along a smooth map. -/
theorem smoothToSingularChain_natural (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ)
    (c : SmoothChain I M k) :
    smoothToSingularChain k (smoothChainMap f hf k c) =
      (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map
          (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))).f k (smoothToSingularChain k c) := by
  have h : (smoothToSingularChain k).comp (smoothChainMap f hf k) =
      ((SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))))
        (ModuleCat.of ℝ (ULift.{u} ℝ))).f k).hom.comp
            (smoothToSingularChain k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, smoothChainMap_single,
      smoothToSingularChain_single, smoothToSingularChain_single, map_smul]
    exact congrArg (fun z => a • z) (σ.toSingularChain_pushforward f hf).symm
  exact LinearMap.congr_fun h c

/-- The smooth-to-continuous homology comparison is natural under smooth maps. -/
theorem smoothToSingularHomologyMap_natural (f : M → N) (hf : ContMDiff I J ∞ f)
    (k : ℕ) (x : smoothSingularHomology I M k) :
    smoothToSingularHomologyMap k (smoothHomologyMap f hf k x) =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map
          (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N))))
            (smoothToSingularHomologyMap k x) := by
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k x
  let φ := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))).map
      (TopCat.ofHom (⟨f, hf.continuous⟩ : C(M, N)))
  let D := (TopCat.toSSet.obj (TopCat.of N)).chainComplex
    (ModuleCat.of ℝ (ULift.{u} ℝ))
  apply (ModuleCat.mono_iff_injective (D.homologyι k)).mp inferInstance
  rw [smoothHomologyMap_smoothCycleClass]
  change D.homologyι k (smoothToSingularHomologyMap k
    (smoothCycleClass k (smoothCyclesMap f hf k z))) =
      D.homologyι k (HomologicalComplex.homologyMap φ k
        (smoothToSingularHomologyMap k (smoothCycleClass k z)))
  rw [smoothToSingularHomologyMap_homologyι]
  have h := congrArg (fun g => g (smoothToSingularHomologyMap k (smoothCycleClass k z)))
    (HomologicalComplex.homologyι_naturality φ k)
  change _ = (HomologicalComplex.opcyclesMap φ k)
    (((TopCat.toSSet.obj (TopCat.of M)).chainComplex
      (ModuleCat.of ℝ (ULift.{u} ℝ))).homologyι k
        (smoothToSingularHomologyMap k (smoothCycleClass k z))) at h
  rw [smoothToSingularHomologyMap_homologyι] at h
  have hp := congrArg (fun g => g (smoothToSingularChain k z.val))
    (HomologicalComplex.p_opcyclesMap φ k)
  exact (congrArg (D.pOpcycles k) (smoothToSingularChain_natural f hf k z.val)).trans
    (hp.symm.trans h.symm)

end Naturality

end Chains

end IndexTheory.DeRham
