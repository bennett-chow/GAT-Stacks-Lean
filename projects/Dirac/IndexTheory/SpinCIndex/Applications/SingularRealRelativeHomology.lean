import IndexTheory.DeRham.SSetCohomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps

/-!
# Relative homology of the actual real singular chain complex

Use the same real singular chains as the smooth/continuous comparison, and
the actual cokernel of the chain map induced by the subspace inclusion.
The quotient projection, maps of pairs and exact sequence are constructed
from these chains. No local generator, orientation or integration identity
is postulated.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.SingularRealRelativeHomology
universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The actual real singular complex used by the de Rham comparison. -/
abbrev realChains (X : Type u) [TopologicalSpace X] :=
  ssetChains (TopCat.toSSet.obj (TopCat.of X))

/-- The chain map induced by the same continuous map of spaces. -/
def realChainMap (f : C(X, Y)) : realChains X ⟶ realChains Y :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
    (ModuleCat.of ℝ (ULift.{u} ℝ))

private theorem realChainMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    realChainMap (g.comp f) = realChainMap f ≫ realChainMap g :=
  ((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))).map_comp (TopCat.ofHom f) (TopCat.ofHom g)

private instance realChainMap_subspace_mono (A : Set X) :
    Mono (realChainMap (singularSubspaceInclusion A)) := by
  have : Mono (TopCat.ofHom (singularSubspaceInclusion A)) :=
    (TopCat.mono_iff_injective _).mpr Subtype.val_injective
  exact inferInstanceAs (Mono
    (((singularChainComplexFunctor (ModuleCat.{u} ℝ)).obj
      (ModuleCat.of ℝ (ULift.{u} ℝ))).map (TopCat.ofHom (singularSubspaceInclusion A))))

/-- The quotient of the actual real chain complex by its subspace chain complex. -/
def relativeRealChains (A : Set X) : ChainComplex (ModuleCat.{u} ℝ) ℕ :=
  cokernel (realChainMap (singularSubspaceInclusion A))

/-- The actual inclusion and quotient projection form the relative short complex. -/
def relativeRealSequence (A : Set X) : ShortComplex (ChainComplex (ModuleCat.{u} ℝ) ℕ) :=
  ShortComplex.mk (realChainMap (singularSubspaceInclusion A))
    (cokernel.π _) (cokernel.condition _)

/-- The relative short complex is exact, with injective inclusion and surjective quotient. -/
theorem relativeRealSequence_shortExact (A : Set X) :
    (relativeRealSequence A).ShortExact where
  exact := (relativeRealSequence A).exact_of_g_is_cokernel (cokernelIsCokernel _)
  mono_f := realChainMap_subspace_mono A
  epi_g := inferInstanceAs (Epi (cokernel.π (realChainMap (singularSubspaceInclusion A))))

/-- Relative real homology is the homology of this quotient, in every degree. -/
abbrev relativeRealHomology (n : ℕ) (A : Set X) : ModuleCat.{u} ℝ :=
  (relativeRealChains A).homology n

/-- The map induced by the original quotient projection. -/
def realAbsoluteToRelative (n : ℕ) (A : Set X) :
    (realChains X).homology n →ₗ[ℝ] relativeRealHomology n A :=
  (HomologicalComplex.homologyMap (relativeRealSequence A).g n).hom

/-- The boundary connecting homomorphism of the actual relative chain sequence. -/
def relativeRealConnecting (n : ℕ) (A : Set X) :
    relativeRealHomology (n + 1) A →ₗ[ℝ] (realChains A).homology n :=
  ((relativeRealSequence_shortExact A).δ (n + 1) n (by simp)).hom

private theorem realChainMap_pair_square (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    realChainMap (singularSubspaceInclusion A) ≫ realChainMap f =
      realChainMap (singularPairRestriction f hf) ≫
        realChainMap (singularSubspaceInclusion B) := by
  rw [← realChainMap_comp, ← realChainMap_comp]
  rfl

/-- The induced map of actual quotient chain complexes, for a continuous map of pairs. -/
def relativeRealChainMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : relativeRealChains A ⟶ relativeRealChains B :=
  cokernel.map _ _ (realChainMap (singularPairRestriction f hf))
    (realChainMap f) (realChainMap_pair_square f hf)

/-- The relative chain map commutes with the original quotient projection. -/
theorem relativeRealChainMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (relativeRealSequence A).g ≫ relativeRealChainMap f hf =
      realChainMap f ≫ (relativeRealSequence B).g :=
  cokernel.π_desc _ _ _

/-- The relative homology map is induced by the same map of pairs. -/
def relativeRealHomologyMap (n : ℕ) (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : relativeRealHomology n A →ₗ[ℝ] relativeRealHomology n B :=
  (HomologicalComplex.homologyMap (relativeRealChainMap f hf) n).hom

/-- Absolute-to-relative homology commutes with every continuous map of pairs. -/
theorem realAbsoluteToRelative_natural (n : ℕ) (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) :
    (relativeRealHomologyMap n f hf).comp (realAbsoluteToRelative n A) =
      (realAbsoluteToRelative n B).comp (HomologicalComplex.homologyMap (realChainMap f) n).hom := by
  have h := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (relativeRealChainMap_projection f hf)
  erw [HomologicalComplex.homologyMap_comp (relativeRealSequence A).g
    (relativeRealChainMap f hf) n,
    HomologicalComplex.homologyMap_comp (realChainMap f) (relativeRealSequence B).g n] at h
  exact congrArg ModuleCat.Hom.hom h

/-- Exactness at absolute homology for the actual pair. -/
theorem relativeReal_exact_absolute (n : ℕ) (A : Set X) :
    Function.Exact
      (HomologicalComplex.homologyMap (realChainMap (singularSubspaceInclusion A)) n)
      (realAbsoluteToRelative n A) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((relativeRealSequence_shortExact A).homology_exact₂ n)

/-- Exactness at relative homology for the actual pair. -/
theorem relativeReal_exact_relative (n : ℕ) (A : Set X) :
    Function.Exact (realAbsoluteToRelative (n + 1) A) (relativeRealConnecting n A) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((relativeRealSequence_shortExact A).homology_exact₃ (n + 1) n (by simp))

/-- Exactness at subspace homology for the actual pair. -/
theorem relativeReal_exact_subspace (n : ℕ) (A : Set X) :
    Function.Exact (relativeRealConnecting n A)
      (HomologicalComplex.homologyMap (realChainMap (singularSubspaceInclusion A)) n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((relativeRealSequence_shortExact A).homology_exact₁ (n + 1) n (by simp))

end IndexTheory.SpinCIndex.SingularRealRelativeHomology
