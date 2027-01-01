/- Selected original producer at IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252.
Import and receiving API adaptations are recorded separately. -/

import Continuation.DeterminantThom.Topology.Homology.IntegralSmallRelativeNaturality
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-! # IntegralDualBiproduct
Original integral Thom producer dependency on the actual carriers. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.IntegralDualBiproduct
open CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
open IntegralSmallCochainComparison IntegralSmallRelativeNaturality
universe u

theorem dualMap_id (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) : dualMap (𝟙 K) = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem dualMap_zero {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} :
    dualMap (0 : K ⟶ L) = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact map_zero φ.hom

theorem dualMap_add {K L : ChainComplex (ModuleCat.{u} ℤ) ℕ} (f g : K ⟶ L) :
    dualMap (f+g) = dualMap f+dualMap g := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  exact map_add φ.hom _ _

/-- The genuine integral dual of a finite binary sum, with explicit maps. -/
def iso (K L : ChainComplex (ModuleCat.{u} ℤ) ℕ) : dual (K ⊞ L) ≅ dual K ⊞ dual L where
  hom := biprod.lift (dualMap biprod.inl) (dualMap biprod.inr)
  inv := biprod.desc (dualMap biprod.fst) (dualMap biprod.snd)
  hom_inv_id := by
    rw [biprod.lift_desc, ← dualMap_comp, ← dualMap_comp, ← dualMap_add, biprod.total, dualMap_id]
  inv_hom_id := by
    apply biprod.hom_ext
    · rw [Category.assoc, biprod.lift_fst, biprod.desc_eq, Preadditive.add_comp]
      simp only [Category.assoc, ← dualMap_comp, biprod.inl_fst, dualMap_id]
      rw [show (biprod.inl : K ⟶ K ⊞ L) ≫ biprod.snd = 0 by simp,
        dualMap_zero, comp_zero, add_zero, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, biprod.lift_snd, biprod.desc_eq, Preadditive.add_comp]
      simp only [Category.assoc, ← dualMap_comp, biprod.inr_snd, dualMap_id]
      rw [show (biprod.inr : L ⟶ K ⊞ L) ≫ biprod.fst = 0 by simp,
        dualMap_zero, comp_zero, zero_add, Category.comp_id, Category.id_comp]

/-- Naturality is proved on the original binary-sum maps. -/
theorem natural {K L K' L' : ChainComplex (ModuleCat.{u} ℤ) ℕ}
    (f : K ⟶ K') (g : L ⟶ L') :
    dualMap (biprod.map f g) ≫ (iso K L).hom =
      (iso K' L').hom ≫ biprod.map (dualMap f) (dualMap g) := by
  apply biprod.hom_ext
  · simp only [iso, Category.assoc, biprod.lift_fst, biprod.map_fst, biprod.lift_fst_assoc]
    rw [← dualMap_comp, biprod.inl_map, dualMap_comp]
  · simp only [iso, Category.assoc, biprod.lift_snd, biprod.map_snd, biprod.lift_snd_assoc]
    rw [← dualMap_comp, biprod.inr_map, dualMap_comp]

end IndexTheory.Index.IntegralDualBiproduct
