import IndexTheory.SpinCIndex.Applications.IntegralRealHomology
import IndexTheory.SpinCIndex.Applications.SingularRealRelativeHomology
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.Additive

/-!
# Coefficient change for the original relative integral homology

The original integral quotient complex maps to the same real quotient used
by the smooth/continuous comparison. This is induced by the actual simplex
coefficient map, descends through the actual cokernel, preserves represented
cycle classes, commutes with absolute-to-relative homology and is natural
for every continuous map of pairs. It is not assumed to be injective.

Restriction of scalars here only reconciles categorical presentations;
its homology comparison is proved to retain the same cycle representative.
No orientation, local generator, integration or index conclusion is an input.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralRealRelativeHomology
universe u
variable {X : Type u} [TopologicalSpace X]

open SingularRealRelativeHomology

/-- Restriction of the same real chain complex to integer scalars. -/
abbrev restrictChainScalars :
    ChainComplex (ModuleCat.{u} ℝ) ℕ ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (ModuleCat.restrictScalars (Int.castRingHom ℝ)).mapHomologicalComplex (ComplexShape.down ℕ)

/-- The actual coefficient change as a morphism of chain complexes. -/
def coefficientChainMap :
    integralSingularChains X ⟶ restrictChainScalars.obj (realChains X) where
  f n := ModuleCat.semilinearMapAddEquiv (Int.castRingHom ℝ)
    ((integralSingularChains X).X n) ((realChains X).X n)
    { toFun := fun c => IntegralRealHomology.coefficientChain n c
      map_add' := map_add _
      map_smul' := by
        intro r c
        exact map_intCast_smul (IntegralRealHomology.coefficientChain n) ℤ ℝ r c }
  comm' n m _ := by
    ext c
    exact (IntegralRealHomology.coefficientChain_d n m c).symm

private def restrictHomologyIso (C : ChainComplex (ModuleCat.{u} ℝ) ℕ) (n : ℕ) :
    (restrictChainScalars.obj C).homology n ≅
      (ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj (C.homology n) :=
  (C.sc n).mapHomologyIso (ModuleCat.restrictScalars (Int.castRingHom ℝ))

/-- The coefficient chain map commutes with every continuous pushforward. -/
theorem coefficientChainMap_natural {Y : Type u} [TopologicalSpace Y] (f : C(X, Y)) :
    integralSingularChainMap f ≫ coefficientChainMap =
      coefficientChainMap ≫ restrictChainScalars.map (realChainMap f) := by
  ext n c
  exact IntegralRealHomology.coefficientChain_natural n f c

/-- The actual coefficient map on the original relative quotient complex. -/
def relativeCoefficientChainMap (A : Set X) :
    integralRelativeChains A ⟶ restrictChainScalars.obj (relativeRealChains A) :=
  cokernel.desc _ (coefficientChainMap ≫
    restrictChainScalars.map (cokernel.π (realChainMap (singularSubspaceInclusion A)))) (by
      rw [← Category.assoc, coefficientChainMap_natural, Category.assoc]
      erw [← Functor.map_comp, cokernel.condition, Functor.map_zero, comp_zero])

/-- The relative coefficient map commutes with the actual chain quotient. -/
theorem relativeCoefficientChainMap_quotient (A : Set X) :
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)) ≫
      relativeCoefficientChainMap A =
        coefficientChainMap ≫
          restrictChainScalars.map (cokernel.π (realChainMap (singularSubspaceInclusion A))) :=
  cokernel.π_desc _ _ _

private theorem restrictHomologyIso_natural {C D : ChainComplex (ModuleCat.{u} ℝ) ℕ}
    (f : C ⟶ D) (n : ℕ) :
    HomologicalComplex.homologyMap (restrictChainScalars.map f) n ≫
      (restrictHomologyIso D n).hom =
        (restrictHomologyIso C n).hom ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℝ)).map
            (HomologicalComplex.homologyMap f n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map f)
    (ModuleCat.restrictScalars (Int.castRingHom ℝ))

private theorem restrictHomologyIso_class (C : ChainComplex (ModuleCat.{u} ℝ) ℕ) (n : ℕ)
    (a : LinearMap.ker ((restrictChainScalars.obj C).sc n).g.hom)
    (b : LinearMap.ker (C.sc n).g.hom) (hab : a.val = b.val) :
    (restrictHomologyIso C n).hom
      (moduleHomologyClass ((restrictChainScalars.obj C).sc n) a) =
        moduleHomologyClass (C.sc n) b := by
  let S := C.sc n
  let F := ModuleCat.restrictScalars (Int.castRingHom ℝ)
  let h := S.moduleCatLeftHomologyData.map F
  have hc : h.cyclesIso.hom
      (((restrictChainScalars.obj C).sc n).moduleCatCyclesIso.inv a) =
      b := by
    apply (ModuleCat.mono_iff_injective h.i).mp inferInstance
    have hi := congrArg (fun f => f
      (((restrictChainScalars.obj C).sc n).moduleCatCyclesIso.inv a))
      h.cyclesIso_hom_comp_i
    have ha := congrArg (fun f => f a)
      ((restrictChainScalars.obj C).sc n).moduleCatCyclesIso_inv_iCycles
    exact hi.trans (ha.trans hab)
  have hp := congrArg (fun f => f
    (((restrictChainScalars.obj C).sc n).moduleCatCyclesIso.inv a))
    h.homologyπ_comp_homologyIso_hom
  change h.homologyIso.hom (moduleHomologyClass ((restrictChainScalars.obj C).sc n) a) =
    h.π (h.cyclesIso.hom (((restrictChainScalars.obj C).sc n).moduleCatCyclesIso.inv a)) at hp
  change (S.mapHomologyIso F).hom
    (moduleHomologyClass ((restrictChainScalars.obj C).sc n) a) = _
  rw [S.moduleCatLeftHomologyData.mapHomologyIso_eq F]
  change S.moduleCatHomologyIso.inv
    (h.homologyIso.hom (moduleHomologyClass ((restrictChainScalars.obj C).sc n) a)) = _
  erw [hp, hc]
  exact (congrArg (fun f => f b) S.moduleCatCyclesIso_inv_π).symm

private theorem coefficientChainMap_homology (n : ℕ) (u : integralSingularHomology n X) :
    (restrictHomologyIso (realChains X) n).hom
      (HomologicalComplex.homologyMap coefficientChainMap n u) =
        IntegralRealHomology.coefficientHomology n u := by
  obtain ⟨c, rfl⟩ := moduleHomologyClass_surjective ((integralSingularChains X).sc n) u
  erw [moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor _ _ n).map coefficientChainMap)]
  erw [restrictHomologyIso_class _ n _
    (IntegralRealHomology.coefficientCycle n c) rfl,
    IntegralRealHomology.coefficientHomology_class]

/-- Integer-to-real relative homology induced by the same coefficient chain map. -/
def coefficientRelativeHomology (n : ℕ) (A : Set X) :
    integralRelativeHomology n A →ₗ[ℤ] (relativeRealChains A).homology n where
  toFun u := (restrictHomologyIso (relativeRealChains A) n).hom
    (HomologicalComplex.homologyMap (relativeCoefficientChainMap A) n u)
  map_add' a b := map_add
    (HomologicalComplex.homologyMap (relativeCoefficientChainMap A) n ≫
      (restrictHomologyIso (relativeRealChains A) n).hom).hom a b
  map_smul' r u := ((HomologicalComplex.homologyMap (relativeCoefficientChainMap A) n ≫
      (restrictHomologyIso (relativeRealChains A) n).hom).hom.map_smul' r u).trans
        (int_smul_eq_zsmul
          ((ModuleCat.restrictScalars (Int.castRingHom ℝ)).obj
            ((relativeRealChains A).homology n)).isModule r _)

/-- The real relative cycle obtained from the same original integral cycle. -/
def relativeCoefficientCycle (n : ℕ) (A : Set X)
    (c : LinearMap.ker ((integralRelativeChains A).sc n).g.hom) :
    LinearMap.ker ((relativeRealChains A).sc n).g.hom :=
  ⟨(relativeCoefficientChainMap A).f n c.val, by
    have h := congrArg (fun f => f c.val)
      ((relativeCoefficientChainMap A).comm n ((ComplexShape.down ℕ).next n))
    change ((relativeRealChains A).sc n).g
      ((relativeCoefficientChainMap A).f n c.val) =
      (relativeCoefficientChainMap A).f ((ComplexShape.down ℕ).next n)
        (((integralRelativeChains A).sc n).g c.val) at h
    rw [show ((integralRelativeChains A).sc n).g c.val = 0 from c.property] at h
    exact h.trans (map_zero
      ((relativeCoefficientChainMap A).f ((ComplexShape.down ℕ).next n)).hom)⟩

/-- Every original relative cycle class maps to its actual real coefficient class. -/
theorem coefficientRelativeHomology_class (n : ℕ) (A : Set X)
    (c : LinearMap.ker ((integralRelativeChains A).sc n).g.hom) :
    coefficientRelativeHomology n A (moduleHomologyClass ((integralRelativeChains A).sc n) c) =
      moduleHomologyClass ((relativeRealChains A).sc n) (relativeCoefficientCycle n A c) := by
  change (restrictHomologyIso (relativeRealChains A) n).hom
    (HomologicalComplex.homologyMap (relativeCoefficientChainMap A) n _) = _
  erw [moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (relativeCoefficientChainMap A))]
  exact restrictHomologyIso_class _ n _ (relativeCoefficientCycle n A c) rfl

/-- Coefficient change preserves the absolute-to-relative image of EVERY supplied class. -/
theorem coefficientRelativeHomology_absolute (n : ℕ) (A : Set X)
    (u : integralSingularHomology n X) :
    coefficientRelativeHomology n A (integralAbsoluteToRelative n A u) =
      realAbsoluteToRelative n A (IntegralRealHomology.coefficientHomology n u) := by
  have h := congrArg (fun f => HomologicalComplex.homologyMap f n)
    (relativeCoefficientChainMap_quotient A)
  erw [HomologicalComplex.homologyMap_comp
    (integralRelativeChainSequence A).g (relativeCoefficientChainMap A) n,
    HomologicalComplex.homologyMap_comp coefficientChainMap
      (restrictChainScalars.map (relativeRealSequence A).g) n] at h
  have h1 := congrArg (fun f => f u) h
  have h2 := congrArg (fun f => f (HomologicalComplex.homologyMap coefficientChainMap n u))
    (restrictHomologyIso_natural (relativeRealSequence A).g n)
  change (restrictHomologyIso (relativeRealChains A) n).hom
    (HomologicalComplex.homologyMap (relativeCoefficientChainMap A) n
      (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g n u)) = _
  change HomologicalComplex.homologyMap (relativeCoefficientChainMap A) n
      (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g n u) =
    HomologicalComplex.homologyMap (restrictChainScalars.map (relativeRealSequence A).g) n
      (HomologicalComplex.homologyMap coefficientChainMap n u) at h1
  change (restrictHomologyIso (relativeRealChains A) n).hom
      (HomologicalComplex.homologyMap (restrictChainScalars.map (relativeRealSequence A).g) n
        (HomologicalComplex.homologyMap coefficientChainMap n u)) =
    HomologicalComplex.homologyMap (relativeRealSequence A).g n
      ((restrictHomologyIso (realChains X) n).hom
        (HomologicalComplex.homologyMap coefficientChainMap n u)) at h2
  rw [h1, h2, coefficientChainMap_homology]
  rfl

/-- The relative coefficient chain map is natural for every continuous map of pairs. -/
theorem relativeCoefficientChainMap_natural {Y : Type u} [TopologicalSpace Y]
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    integralRelativeChainMap f hf ≫ relativeCoefficientChainMap B =
      relativeCoefficientChainMap A ≫ restrictChainScalars.map (relativeRealChainMap f hf) := by
  apply (cancel_epi (cokernel.π
    (integralSingularChainMap (singularSubspaceInclusion A)))).mp
  erw [← Category.assoc, ← (integralRelativeSequenceMap f hf).comm₂₃, Category.assoc,
    relativeCoefficientChainMap_quotient B]
  erw [← Category.assoc, coefficientChainMap_natural f, Category.assoc,
    ← restrictChainScalars.map_comp (realChainMap f) (relativeRealSequence B).g,
    ← relativeRealChainMap_projection f hf]
  erw [restrictChainScalars.map_comp (relativeRealSequence A).g (relativeRealChainMap f hf),
    ← Category.assoc, ← relativeCoefficientChainMap_quotient A,
    Category.assoc]

/-- The relative homology coefficient map preserves the original maps of pairs. -/
theorem coefficientRelativeHomology_natural (n : ℕ) {Y : Type u} [TopologicalSpace Y]
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B)
    (u : integralRelativeHomology n A) :
    coefficientRelativeHomology n B (integralRelativeHomologyMap n f hf u) =
      relativeRealHomologyMap n f hf (coefficientRelativeHomology n A u) := by
  have h := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (relativeCoefficientChainMap_natural f hf)
  erw [HomologicalComplex.homologyMap_comp
    (integralRelativeChainMap f hf) (relativeCoefficientChainMap B) n,
    HomologicalComplex.homologyMap_comp (relativeCoefficientChainMap A)
      (restrictChainScalars.map (relativeRealChainMap f hf)) n] at h
  have h1 := congrArg (fun k => k u) h
  have h2 := congrArg (fun k => k
    (HomologicalComplex.homologyMap (relativeCoefficientChainMap A) n u))
    (restrictHomologyIso_natural (relativeRealChainMap f hf) n)
  change (restrictHomologyIso (relativeRealChains B) n).hom
    ((HomologicalComplex.homologyMap (integralRelativeChainMap f hf) n ≫
      HomologicalComplex.homologyMap (relativeCoefficientChainMap B) n) u) = _
  rw [h1]
  exact h2

end IndexTheory.SpinCIndex.IntegralRealRelativeHomology
