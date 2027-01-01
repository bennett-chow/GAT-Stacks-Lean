/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralSmallRelativeCochains

/-! # IntegralSmallRelativeNaturality
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralSmallRelativeNaturality
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology Set
open IntegralSmallChainNaturality IntegralSmallCochainComparison
universe u v w
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {ι : Type v} {κ : Type w}

/-- A cover-compatible map of original pairs is cover-compatible on the
actual subspaces and their induced covers. -/
theorem pair_cover (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (U : ι → Set X) (V : κ → Set Y)
    (hUV : ∀ i, ∃ j, MapsTo f (U i) (V j)) :
    ∀ i, ∃ j, MapsTo (singularPairRestriction f hf) (subspaceCover A U i) (subspaceCover B V j)
      := by
  intro i
  obtain ⟨j, hj⟩ := hUV i
  exact ⟨j, fun _ h => hj h⟩

/-- The small chain square for the original pair map commutes strictly. -/
theorem pair_square (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (U : ι → Set X) (V : κ → Set Y)
    (hUV : ∀ i, ∃ j, MapsTo f (U i) (V j)) :
    subspaceInclusion A U ≫ IntegralSmallChainNaturality.map f U V hUV =
      IntegralSmallChainNaturality.map (singularPairRestriction f hf)
        (subspaceCover A U) (subspaceCover B V) (pair_cover f hf U V hUV) ≫ subspaceInclusion B
          V := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  exact congrArg (fun q : integralSingularChains A ⟶ integralSingularChains Y => q.f n c.val)
    (integralSingularChainMap_pair_square f hf)

theorem dualMap_comp {K L M : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L) (g : L ⟶ M) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

/-- The dual square retains the actual original subspace restriction. -/
theorem restriction_square (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (U : ι → Set X) (V : κ → Set Y)
    (hUV : ∀ i, ∃ j, MapsTo f (U i) (V j)) :
    restriction B V ≫ dualMap (IntegralSmallChainNaturality.map (singularPairRestriction f hf)
        (subspaceCover A U) (subspaceCover B V) (pair_cover f hf U V hUV)) =
      dualMap (IntegralSmallChainNaturality.map f U V hUV) ≫ restriction A U := by
  have h := congrArg (fun q => dualMap q) (pair_square f hf U V hUV)
  rw [dualMap_comp, dualMap_comp] at h
  exact h.symm

/-- The actual induced map on the relative small-pair cochain complexes. -/
def map (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (U : ι → Set X) (V : κ → Set Y)
    (hUV : ∀ i, ∃ j, MapsTo f (U i) (V j)) :
    IntegralSmallRelativeCochains.relative B V ⟶ IntegralSmallRelativeCochains.relative A U :=
  kernel.map _ _ (dualMap (IntegralSmallChainNaturality.map f U V hUV))
    (dualMap (IntegralSmallChainNaturality.map (singularPairRestriction f hf)
      (subspaceCover A U) (subspaceCover B V) (pair_cover f hf U V hUV)))
    (restriction_square f hf U V hUV)

theorem absolute_comparison_natural (f : C(X, Y)) (U : ι → Set X) (V : κ → Set Y)
    (hUV : ∀ i, ∃ j, MapsTo f (U i) (V j)) :
    integralSingularCochainMap f ≫ IntegralSmallCochainComparison.comparison U =
      IntegralSmallCochainComparison.comparison V ≫ dualMap (IntegralSmallChainNaturality.map f
        U V hUV) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

/-- Naturality of the original-relative to induced-small-relative comparison.
This supplies the actual chart/pair restriction square needed before gluing. -/
theorem comparison_natural (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (U : ι → Set X) (V : κ → Set Y)
    (hUV : ∀ i, ∃ j, MapsTo f (U i) (V j)) :
    integralRelativeCochainMap f hf ≫ IntegralSmallRelativeCochains.comparison A U =
      IntegralSmallRelativeCochains.comparison B V ≫ map f hf U V hUV := by
  apply (cancel_mono (kernel.ι (restriction A U))).mp
  have hcA : IntegralSmallRelativeCochains.comparison A U ≫ kernel.ι (restriction A U) =
      integralRelativeCochainInclusion A ≫ IntegralSmallCochainComparison.comparison U :=
    kernel.lift_ι _ _ _
  have hcB : IntegralSmallRelativeCochains.comparison B V ≫ kernel.ι (restriction B V) =
      integralRelativeCochainInclusion B ≫ IntegralSmallCochainComparison.comparison V :=
    kernel.lift_ι _ _ _
  have hm : map f hf U V hUV ≫ kernel.ι (restriction A U) =
      kernel.ι (restriction B V) ≫ dualMap (IntegralSmallChainNaturality.map f U V hUV) :=
    kernel.lift_ι _ _ _
  calc
    (integralRelativeCochainMap f hf ≫ IntegralSmallRelativeCochains.comparison A U) ≫
        kernel.ι (restriction A U) = integralRelativeCochainMap f hf ≫
        (integralRelativeCochainInclusion A ≫ IntegralSmallCochainComparison.comparison U) := by
      rw [Category.assoc, hcA]
    _ = (integralRelativeCochainInclusion B ≫ integralSingularCochainMap f) ≫
        IntegralSmallCochainComparison.comparison U := by
      rw [← Category.assoc, integralRelativeCochainMap_inclusion]
    _ = integralRelativeCochainInclusion B ≫
        (IntegralSmallCochainComparison.comparison V ≫
          dualMap (IntegralSmallChainNaturality.map f U V hUV)) := by
      rw [Category.assoc, absolute_comparison_natural f U V hUV]
    _ = (IntegralSmallRelativeCochains.comparison B V ≫ kernel.ι (restriction B V)) ≫
        dualMap (IntegralSmallChainNaturality.map f U V hUV) := by
      rw [hcB, Category.assoc]
    _ = (IntegralSmallRelativeCochains.comparison B V ≫ map f hf U V hUV) ≫
        kernel.ι (restriction A U) := by
      rw [Category.assoc, Category.assoc, hm]


end IndexTheory.Index.IntegralSmallRelativeNaturality
