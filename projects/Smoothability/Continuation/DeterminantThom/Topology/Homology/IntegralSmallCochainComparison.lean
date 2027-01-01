/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralSmallChainNaturality
import Continuation.DeterminantThom.Topology.Homology.IntegralSmallChainSplitting
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeCochains

/-! # IntegralSmallCochainComparison
Original integral Thom producer dependency on the actual carriers. -/

/-! Integral dualization uses the same linear Yoneda construction as pinned
CochainExcision. Its private homotopy argument is exposed here for the actual
induced-cover pair comparison; no general exactness of integral duals is used. -/
noncomputable section
namespace IndexTheory.Index.IntegralSmallCochainComparison
open CategoryTheory CategoryTheory.Limits Opposite DifferentialGeometry.Topology Set
universe u v
abbrev dual (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) :
    CochainComplex (ModuleCat.{u} ℤ) ℕ :=
  (((linearYoneda ℤ (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).mapHomologicalComplex
    (.up ℕ)).obj K.op

def dualMap {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L) :
    dual L ⟶ dual K :=
  (((linearYoneda ℤ (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).mapHomologicalComplex
    (.up ℕ)).map ((HomologicalComplex.opFunctor (ModuleCat.{u} ℤ) (.down ℕ)).map f.op)

def dualHomotopyEquiv
    {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (e : HomotopyEquiv K L) :
    HomotopyEquiv (dual L) (dual K) where
  hom := dualMap e.hom
  inv := dualMap e.inv
  homotopyHomInvId := by
    let F := (linearYoneda ℤ (ModuleCat.{u} ℤ)).obj integralSingularCoefficients
    let G := HomologicalComplex.opFunctor (ModuleCat.{u} ℤ) (.down ℕ)
    change Homotopy
      ((F.mapHomologicalComplex (ComplexShape.down ℕ).symm).map (G.map e.hom.op) ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ).symm).map (G.map e.inv.op)) (𝟙 _)
    rw [← (F.mapHomologicalComplex (ComplexShape.down ℕ).symm).map_comp,
      ← (F.mapHomologicalComplex (ComplexShape.down ℕ).symm).map_id]
    apply F.mapHomotopy
    rw [← G.map_comp, ← G.map_id]
    simpa only [op_comp, op_id] using e.homotopyInvHomId.op
  homotopyInvHomId := by
    let F := (linearYoneda ℤ (ModuleCat.{u} ℤ)).obj integralSingularCoefficients
    let G := HomologicalComplex.opFunctor (ModuleCat.{u} ℤ) (.down ℕ)
    change Homotopy
      ((F.mapHomologicalComplex (ComplexShape.down ℕ).symm).map (G.map e.inv.op) ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ).symm).map (G.map e.hom.op)) (𝟙 _)
    rw [← (F.mapHomologicalComplex (ComplexShape.down ℕ).symm).map_comp,
      ← (F.mapHomologicalComplex (ComplexShape.down ℕ).symm).map_id]
    apply F.mapHomotopy
    rw [← G.map_comp, ← G.map_id]
    simpa only [op_comp, op_id] using e.homotopyHomInvId.op


variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- Integral cochains on the genuine small singular complex. -/
abbrev smallCochains (U : ι → Set X) := dual (integralSingularSmallComplex U)

/-- Restriction of original integral cochains to actual small chains. -/
def comparison (U : ι → Set X) : integralSingularCochains X ⟶ smallCochains U :=
  (integralSingularCochainsDualIso X).inv ≫ dualMap (integralSingularSmallInclusion U)

/-- The actual restriction is a quasi-isomorphism for an open cover. -/
theorem comparison_quasiIso (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) : QuasiIso (comparison U) := by
  have : QuasiIso (dualMap (integralSingularSmallInclusion U)) := by
    obtain ⟨e, he⟩ := IntegralSmallChainSplitting.homotopyEquiv U hU hcover
    rw [← he]
    exact inferInstanceAs (QuasiIso (dualHomotopyEquiv e).hom)
  exact inferInstanceAs (QuasiIso ((integralSingularCochainsDualIso X).inv ≫
    dualMap (integralSingularSmallInclusion U)))

/-- Restriction to the genuine small chains of A for its induced cover. -/
def restriction (A : Set X) (U : ι → Set X) :
    smallCochains U ⟶ smallCochains (IntegralSmallChainNaturality.subspaceCover A U) :=
  dualMap (IntegralSmallChainNaturality.subspaceInclusion A U)

/-- The full-to-small pair comparison square is strict on actual cochains. -/
theorem comparison_square (A : Set X) (U : ι → Set X) :
    integralSingularCochainMap (singularSubspaceInclusion A) ≫
        comparison (IntegralSmallChainNaturality.subspaceCover A U) =
      comparison U ≫ restriction A U := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

/-- The actual small-cochain restriction is degreewise surjective over Z.
Extend first from small chains in A, then from A into X, then restrict to the
small chains of X. These are genuine degreewise extensions, not chain maps. -/
theorem restriction_surjective (A : Set X) (U : ι → Set X) (n : ℕ) :
    Function.Surjective ((restriction A U).f n) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := IntegralSmallChainSplitting.extend_functional n
    (IntegralSmallChainNaturality.subspaceCover A U) φ.hom
  obtain ⟨χ, hχ⟩ := integralSingularCochainPullback_subspace_surjective n A ψ
  refine ⟨ModuleCat.ofHom (χ.comp (integralSingularSmallChains n U).subtype), ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change χ ((integralSingularChainMap (singularSubspaceInclusion A)).f n c.val) = φ.hom c
  have h₁ := LinearMap.congr_fun hχ c.val
  have h₂ := LinearMap.congr_fun hψ c
  exact h₁.trans h₂

end IndexTheory.Index.IntegralSmallCochainComparison
