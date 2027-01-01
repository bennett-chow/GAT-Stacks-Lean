import Continuation.KirbySiebenmannE8BoundaryHomology.Orientation
import Smoothability.Topology.RelativeIntersection

/-! All eight true boundary-relative cocore evaluations on the original lifted core classes. -/
noncomputable section
open Set Topology CategoryTheory Metric
namespace Smoothability.EightPlumbing
open Kummer TauCeti

local instance : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
local notation "Rℤ" => ModuleCat.of ℤ ℤ
private abbrev wholeDisk := TopPair.ofSubset (X := TopCat.of UnitDisk) univ

private theorem wholeDisk_zero : Subsingleton (wholeDisk.singularCohomology Rℤ ℤ Rℤ 2) := by
  let : ContractibleSpace UnitDisk :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.mpr zero_le_one)
  let : ContractibleSpace wholeDisk.snd := (Homeomorph.Set.univ UnitDisk).contractibleSpace
  let : Subsingleton (singularModuleCohomology ℤ 1 wholeDisk.snd) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularModuleCohomology_contractible
      ℤ 1 (X := wholeDisk.snd) (by decide))
  let : Subsingleton (singularModuleCohomology ℤ 2 wholeDisk.snd) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularModuleCohomology_contractible
      ℤ 2 (X := wholeDisk.snd) (by decide))
  let : Subsingleton (singularModuleCohomology ℤ 2 wholeDisk.fst) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularModuleCohomology_contractible
      ℤ 2 (X := UnitDisk) (by decide))
  exact (relativeCohomologyTwo_bijective ℤ wholeDisk).injective.subsingleton

private def intoWhole : cocoreDomain ⟶ wholeDisk :=
  TopPair.ofSubsetMap (𝟙 _) fun _ _ => trivial

private def away {i j : Fin 8} (h : i ≠ j) : wholeDisk ⟶ corePair j :=
  TopPair.ofSubsetMap (TopCat.ofHom (cocoreDisk i)) fun s _ hc => by
    obtain ⟨p, hp⟩ := hc
    exact cocoreDisk_avoids_other_block h s ⟨zeroSection p, hp⟩

theorem cocorePair_other_class {i j : Fin 8} (h : i ≠ j) :
    TopPair.singularCohomologyMap (cocorePair i) 2 (relativeCoreClass j) = 0 := by
  let pull {P Q : TopPair} (f : P ⟶ Q) :=
    TopPair.singularCohomologyMap (R := Rℤ) (k := ℤ) (M := Rℤ) f 2
  have hc {P Q T : TopPair} (f : P ⟶ Q) (g : Q ⟶ T) (a : T.singularCohomology Rℤ ℤ Rℤ 2) :
      pull (f ≫ g) a = pull f (pull g a) := by
    simp only [pull, TopPair.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
  have he : cocorePair i ≫ boundaryToCore j = intoWhole ≫ away h := by
    apply TopPair.hom_ext_of_fst
    rfl
  have hz : pull (away h) (coreThomClass j) = 0 := wholeDisk_zero.elim _ _
  change pull (cocorePair i) (pull (boundaryToCore j) (coreThomClass j)) = _
  rw [← hc, he, hc, hz, map_zero]

/-- Evaluating the original lifted core class on the true i-th boundary-relative meridian
disk by positive winding reads exactly its i-th coordinate. -/
theorem cocorePair_period (i j : Fin 8) :
    cocoreDiskPeriod (TopPair.singularCohomologyMap (cocorePair i) 2 (relativeCoreClass j)) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, cocorePair_own_period]
  · rw [ite_eq_right h, cocorePair_other_class h, map_zero]

end Smoothability.EightPlumbing
