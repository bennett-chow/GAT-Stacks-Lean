import Continuation.SignatureSmoothHomology.Cycles
import Continuation.SignatureSmoothHomology.SimplexInjection
import Continuation.DeterminantComparison.Topology.SSetCohomology

/-! The original smooth-to-continuous singular chain map and its induced map on homology. -/
noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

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

private theorem ssetChainRepr_smoothSimplex {k : ℕ} (σ : SmoothSimplex I M k) :
    ssetChainRepr (TopCat.toSSet.obj (TopCat.of M)) k σ.toSingularChain =
      Finsupp.single σ.toSingularSimplex 1 :=
  ssetChainRepr_ι σ.toSingularSimplex 1

private theorem singularChainRepr_smoothToSingularChain (k : ℕ) (c : SmoothChain I M k) :
    ssetChainRepr (TopCat.toSSet.obj (TopCat.of M)) k (smoothToSingularChain k c) =
      Finsupp.mapDomain SmoothSimplex.toSingularSimplex c := by
  have h : (ssetChainRepr (TopCat.toSSet.obj (TopCat.of M)) k).toLinearMap.comp
      (smoothToSingularChain (I := I) (M := M) k) =
        Finsupp.lmapDomain ℝ ℝ SmoothSimplex.toSingularSimplex := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, smoothToSingularChain_single, map_smul]
    change a • ssetChainRepr (TopCat.toSSet.obj (TopCat.of M)) k σ.toSingularChain = _
    rw [ssetChainRepr_smoothSimplex]
    change a • Finsupp.single σ.toSingularSimplex 1 =
      Finsupp.mapDomain SmoothSimplex.toSingularSimplex (Finsupp.single σ a)
    rw [Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact LinearMap.congr_fun h c

/-- Forgetting smoothness is injective on chains, in every degree including zero. -/
theorem smoothToSingularChain_injective (k : ℕ) :
    Function.Injective (smoothToSingularChain (I := I) (M := M) k) := by
  intro c d h
  have he := congrArg (ssetChainRepr (TopCat.toSSet.obj (TopCat.of M)) k) h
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

end IndexTheory.DeRham
