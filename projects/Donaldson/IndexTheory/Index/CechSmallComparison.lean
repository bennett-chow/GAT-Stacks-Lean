import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SmallHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CochainHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Tactic.Linter

/-!
# S00a, G4 (support): small integral cochains compute integral cohomology

This module re-proves, under fresh names, the parts of the Codex modules
`IndexTheory.Index.IntegralSmallChainSplitting` (`projective`, `homotopyEquiv`) and
`IndexTheory.Index.IntegralSmallCochainComparison` (`dual`, `dualMap`, `dualHomotopyEquiv`,
`smallCochains`, `comparison`, `comparison_quasiIso`) that the Čech–singular comparison needs. The
proofs are those of the Codex sources, unchanged. They are reproduced here because the compiled
Codex modules are not part of this iteration's pinned object mirror (`hodge-mirror01`), while all
of their DG and Mathlib dependencies are.

* `projective`: the small chain groups are free, hence projective;
* `homotopyEquiv`: for an open cover, the small-chain inclusion is a homotopy equivalence;
* `comparison_quasiIso`: restriction of integral cochains to small chains is a quasi-isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DifferentialGeometry.Topology Set Module

namespace IndexTheory.Index.CechSingular.SmallComparison

universe u v

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- The small chain group is free on the small simplices, hence projective. -/
theorem projective (n : ℕ) (U : ι → Set X) :
    Projective (ModuleCat.of ℤ (integralSingularSmallChains n U)) := by
  classical
  let s : Set (integralSingularSimplex n X) :=
    {σ | ∃ i, Set.range (integralSingularSimplexEquiv n X σ) ⊆ U i}
  let S := Submodule.span ℤ (Set.range (fun σ : s => integralSingularChainBasis n X σ.val))
  let : Module ℤ S := S.module
  let b : Basis s ℤ S := Basis.span ((integralSingularChainBasis n X).linearIndependent.comp
    (fun σ : s => σ.val) Subtype.val_injective)
  have hS : S = integralSingularSmallChains n U := by
    rw [integralSingularSmallChains_eq_span_basis, Set.image_eq_range]
  exact ModuleCat.projective_of_free (b.map (LinearEquiv.ofEq S _ hS))

/-- For an open cover, the small-chain inclusion is the forward map of a chain homotopy
equivalence (projectivity plus the DG small-chain quasi-isomorphism). -/
theorem homotopyEquiv (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ e : HomotopyEquiv (integralSingularSmallComplex U) (integralSingularChains X),
      e.hom = integralSingularSmallInclusion U := by
  let (n : ℕ) : Projective ((integralSingularSmallComplex U).X n) := projective n U
  exact (ChainComplex.quasiIso_iff_of_projective (integralSingularSmallInclusion U)).mp
    (integralSingularSmallInclusion_quasiIso U hU hcover)

/-- Integral dual of a chain complex (linear Yoneda into the coefficients). -/
abbrev dual (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) :
    CochainComplex (ModuleCat.{u} ℤ) ℕ :=
  (((linearYoneda ℤ (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).mapHomologicalComplex
    (.up ℕ)).obj K.op

/-- The dual of a chain map. -/
def dualMap {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f : K ⟶ L) :
    dual L ⟶ dual K :=
  (((linearYoneda ℤ (ModuleCat.{u} ℤ)).obj integralSingularCoefficients).mapHomologicalComplex
    (.up ℕ)).map ((HomologicalComplex.opFunctor (ModuleCat.{u} ℤ) (.down ℕ)).map f.op)

/-- Dualizing a homotopy equivalence. -/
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

/-- Integral cochains on the small singular complex. -/
abbrev smallCochains (U : ι → Set X) := dual (integralSingularSmallComplex U)

/-- Restriction of integral cochains to small chains. -/
def comparison (U : ι → Set X) : integralSingularCochains X ⟶ smallCochains U :=
  (integralSingularCochainsDualIso X).inv ≫ dualMap (integralSingularSmallInclusion U)

/-- For an open cover, the restriction to small cochains is a quasi-isomorphism. -/
theorem comparison_quasiIso (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) : QuasiIso (comparison U) := by
  have : QuasiIso (dualMap (integralSingularSmallInclusion U)) := by
    obtain ⟨e, he⟩ := homotopyEquiv U hU hcover
    rw [← he]
    exact inferInstanceAs (QuasiIso (dualHomotopyEquiv e).hom)
  exact inferInstanceAs (QuasiIso ((integralSingularCochainsDualIso X).inv ≫
    dualMap (integralSingularSmallInclusion U)))

end IndexTheory.Index.CechSingular.SmallComparison

#lint- only unusedArguments simpNF checkType synTaut
