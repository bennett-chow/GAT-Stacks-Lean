import Continuation.KirbySiebenmannClassifyingPair.Cylinder

/-! Stabilization of the realized relative pair and of its degree-four restriction test. -/
noncomputable section
open CategoryTheory Set TauCeti
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F V : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Z₂" => ZMod 2
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

theorem realizedBarStabilization_square :
    SSet.toTop.map (plBarStabilization F V) ≫ SSet.toTop.map (plBarInclusion (F × V)) =
      SSet.toTop.map (plBarInclusion F) ≫ SSet.toTop.map (topBarStabilization F V) := by
  rw [← Functor.map_comp, ← Functor.map_comp, plBarStabilization_inclusion]

private def cylinderMapOfSquare {A B A' B' : TopCat.{0}} (f : A ⟶ B) (g : A' ⟶ B')
    (l : A ⟶ A') (r : B ⟶ B') (h : l ≫ g = f ≫ r) :
    C(MappingCylinder f.hom, MappingCylinder g.hom) :=
  MappingCylinder.lift
    ((MappingCylinder.mkCyl g.hom).comp ⟨fun p => (p.1, l p.2),
      continuous_fst.prodMk (l.hom.continuous.comp continuous_snd)⟩)
    ((MappingCylinder.mkBase g.hom).comp r.hom) fun x => by
      change MappingCylinder.mkCyl g.hom (1, l x) = MappingCylinder.mkBase g.hom (r (f x))
      rw [MappingCylinder.mkCyl_one]
      exact congrArg (MappingCylinder.mkBase g.hom) (ConcreteCategory.congr_hom h x)

/-- The cylinder pair map uses the actual stabilization on both PL and TOP families. -/
def cylinderStabilization : cylinderPair F ⟶ cylinderPair (F × V) :=
  TopPair.ofSubsetMap (TopCat.ofHom (cylinderMapOfSquare
    (SSet.toTop.map (plBarInclusion F)) (SSet.toTop.map (plBarInclusion (F × V)))
    (SSet.toTop.map (plBarStabilization F V)) (SSet.toTop.map (topBarStabilization F V))
    (realizedBarStabilization_square F V))) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨SSet.toTop.map (plBarStabilization F V) x, rfl⟩)

/-- Pulling back a relative class and then forgetting the subspace agrees with the
absolute pullback through the stabilized mapping cylinder. -/
theorem cylinderStabilization_relative_four
    (a : (cylinderPair (F × V)).singularCohomology R₂ Z₂ R₂ 4) :
    TopCat.singularCohomologyMap (TopPair.Hom.fst (cylinderStabilization F V)) 4
      ((cylinderPair (F × V)).singularCohomologyπ R₂ Z₂ R₂ 4 a) =
      (cylinderPair F).singularCohomologyπ R₂ Z₂ R₂ 4
        (TopPair.singularCohomologyMap (cylinderStabilization F V) 4 a) :=
  ConcreteCategory.congr_hom
    (TopPair.singularCohomologyπ_naturality (R := R₂) (k := Z₂) (M := R₂)
      (cylinderStabilization F V) 4) a

end Smoothability.TopologicalHomeomorphismFamily
