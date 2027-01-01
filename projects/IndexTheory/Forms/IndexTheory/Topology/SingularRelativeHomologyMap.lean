import IndexTheory.Topology.SingularRelativeHomology
import DifferentialGeometry.Topology.Homology.Relative.Map

/-! # Naturality of the comparison between singular relative chain models

The cokernel comparison commutes with maps of pairs and with the connecting homomorphisms
of the canonical long exact sequences, in both directions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DifferentialGeometry.Homology

universe u

variable {k : Type u} [Ring k]

section Naturality

variable (R : ModuleCat.{u} k) {X Y : TopCat.{u}} {A : Set X} {B : Set Y}

/-- The forward chain comparison is natural for continuous maps of pairs. -/
theorem relativeChainComplexSingularPairIso_hom_natural (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    relativeChainMap R f hf ≫ (relativeChainComplexSingularPairIso Y B R).hom =
      (relativeChainComplexSingularPairIso X A R).hom ≫
        SSetPair.chainComplexMap (Topology.SingularPair.pairMap f hf) R := by
  have : Epi (relativeProjection X A R) := inferInstanceAs (Epi (cokernel.π _))
  apply (cancel_epi (relativeProjection X A R)).mp
  rw [← Category.assoc, relativeProjection_chainMap, Category.assoc,
    relativeProjection_singularPairIso_hom, ← Category.assoc,
    relativeProjection_singularPairIso_hom]
  exact NatTrans.naturality ((SSetPair.chainComplexFunctorπ (ModuleCat.{u} k)).app R)
    (Topology.SingularPair.pairMap f hf)

/-- The inverse chain comparison is natural for continuous maps of pairs. -/
theorem relativeChainComplexSingularPairIso_inv_natural (f : X ⟶ Y) (hf : Set.MapsTo f A B) :
    (relativeChainComplexSingularPairIso X A R).inv ≫ relativeChainMap R f hf =
      SSetPair.chainComplexMap (Topology.SingularPair.pairMap f hf) R ≫
        (relativeChainComplexSingularPairIso Y B R).inv := by
  calc
    _ = ((relativeChainComplexSingularPairIso X A R).inv ≫
        (relativeChainMap R f hf ≫ (relativeChainComplexSingularPairIso Y B R).hom)) ≫
          (relativeChainComplexSingularPairIso Y B R).inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    _ = ((relativeChainComplexSingularPairIso X A R).inv ≫
        ((relativeChainComplexSingularPairIso X A R).hom ≫
          SSetPair.chainComplexMap (Topology.SingularPair.pairMap f hf) R)) ≫
            (relativeChainComplexSingularPairIso Y B R).inv :=
      congrArg (fun g => ((relativeChainComplexSingularPairIso X A R).inv ≫ g) ≫
        (relativeChainComplexSingularPairIso Y B R).inv)
        (relativeChainComplexSingularPairIso_hom_natural R f hf)
    _ = _ := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- The forward comparison of relative homology is natural for continuous maps of pairs. -/
theorem relativeHomologySingularPairIso_hom_natural (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ) :
    relativeHomologyMap R f hf n ≫ (relativeHomologySingularPairIso Y B R n).hom =
      (relativeHomologySingularPairIso X A R n).hom ≫
        SSetPair.homologyMap (Topology.SingularPair.pairMap f hf) R n := by
  change _root_.HomologicalComplex.homologyMap (relativeChainMap R f hf) n ≫
      _root_.HomologicalComplex.homologyMap (relativeChainComplexSingularPairIso Y B R).hom n =
    _root_.HomologicalComplex.homologyMap (relativeChainComplexSingularPairIso X A R).hom n ≫
      _root_.HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (Topology.SingularPair.pairMap f hf) R) n
  rw [← _root_.HomologicalComplex.homologyMap_comp,
    ← _root_.HomologicalComplex.homologyMap_comp,
    relativeChainComplexSingularPairIso_hom_natural]

/-- The inverse comparison of relative homology is natural for continuous maps of pairs. -/
theorem relativeHomologySingularPairIso_inv_natural (f : X ⟶ Y) (hf : Set.MapsTo f A B) (n : ℕ) :
    (relativeHomologySingularPairIso X A R n).inv ≫ relativeHomologyMap R f hf n =
      SSetPair.homologyMap (Topology.SingularPair.pairMap f hf) R n ≫
        (relativeHomologySingularPairIso Y B R n).inv := by
  change _root_.HomologicalComplex.homologyMap (relativeChainComplexSingularPairIso X A R).inv n ≫
      _root_.HomologicalComplex.homologyMap (relativeChainMap R f hf) n =
    _root_.HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (Topology.SingularPair.pairMap f hf) R) n ≫
      _root_.HomologicalComplex.homologyMap (relativeChainComplexSingularPairIso Y B R).inv n
  rw [← _root_.HomologicalComplex.homologyMap_comp,
    ← _root_.HomologicalComplex.homologyMap_comp,
    relativeChainComplexSingularPairIso_inv_natural]

end Naturality

section Connecting

variable (X : TopCat.{u}) (A : Set X) (R : ModuleCat.{u} k)

private def relativeShortComplexSingularPairMap :
    relativeShortComplex X A R ⟶ (Topology.SingularPair.pair X A).chainComplexShortComplex R where
  τ₁ := 𝟙 _
  τ₂ := 𝟙 _
  τ₃ := (relativeChainComplexSingularPairIso X A R).hom
  comm₁₂ := by
    change 𝟙 _ ≫ relativeInclusion X A R = relativeInclusion X A R ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  comm₂₃ := by
    change 𝟙 _ ≫ (Topology.SingularPair.pair X A).chainComplexπ R =
      relativeProjection X A R ≫ (relativeChainComplexSingularPairIso X A R).hom
    rw [Category.id_comp, relativeProjection_singularPairIso_hom]

/-- The forward homology comparison commutes with the actual connecting homomorphisms. -/
theorem relativeConnecting_singularPairIso_hom (n : ℕ) :
    (relativeHomologySingularPairIso X A R (n + 1)).hom ≫
        (Topology.SingularPair.pair X A).homologyδ R (n + 1) n rfl =
      relativeConnecting X A R n := by
  have h := _root_.HomologicalComplex.HomologySequence.δ_naturality
    (relativeShortComplexSingularPairMap X A R) (relativeShortExact X A R)
    ((Topology.SingularPair.pair X A).shortExact_chainComplexShortComplex R) (n + 1) n rfl
  change _ ≫ _root_.HomologicalComplex.homologyMap (𝟙 _) n =
    _root_.HomologicalComplex.homologyMap (relativeChainComplexSingularPairIso X A R).hom
      (n + 1) ≫ _ at h
  rw [_root_.HomologicalComplex.homologyMap_id] at h
  change relativeConnecting X A R n ≫ 𝟙 _ =
    (relativeHomologySingularPairIso X A R (n + 1)).hom ≫
      (Topology.SingularPair.pair X A).homologyδ R (n + 1) n rfl at h
  rw [Category.comp_id] at h
  exact h.symm

/-- The inverse homology comparison also commutes with the connecting homomorphisms. -/
theorem relativeConnecting_singularPairIso_inv (n : ℕ) :
    (relativeHomologySingularPairIso X A R (n + 1)).inv ≫ relativeConnecting X A R n =
      (Topology.SingularPair.pair X A).homologyδ R (n + 1) n rfl := by
  calc
    _ = (relativeHomologySingularPairIso X A R (n + 1)).inv ≫
        ((relativeHomologySingularPairIso X A R (n + 1)).hom ≫
          (Topology.SingularPair.pair X A).homologyδ R (n + 1) n rfl) :=
      congrArg (fun g => (relativeHomologySingularPairIso X A R (n + 1)).inv ≫ g)
        (relativeConnecting_singularPairIso_hom X A R n).symm
    _ = _ := by
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end Connecting

end DifferentialGeometry.Homology
