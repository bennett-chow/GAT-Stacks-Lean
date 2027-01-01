/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeProductFiber
public import TauCeti.AlgebraicTopology.Singular.Reduced
/-! # Low-degree relative product comparison for a connected factor. -/
public section
open CategoryTheory Limits AlgebraicTopology
open scoped TensorProduct
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k]

/-- Original H0 normalization comes from the actual augmentation. -/
theorem isIso_singularHomologyMap_zero_of_pathConnected {X Y : TopCat.{0}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).map f) := by
  have he : ((singularHomologyFunctor (ModuleCat.{0} k) 0).obj (ModuleCat.of k k)).map f =
      X.singularHomology₀ε (ModuleCat.of k k) ≫ inv (Y.singularHomology₀ε (ModuleCat.of k k)) := by
    apply (cancel_mono (Y.singularHomology₀ε (ModuleCat.of k k))).mp
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      TauCeti.singularHomologyMap_singularHomology₀ε]
  rw [he]
  infer_instance

variable (X : TopCat.{0}) [PathConnectedSpace X] (P : TopPair.{0})
local notation "R" => ModuleCat.of k k

/-- A chosen actual fibre detects homology maps when every positive-base tensor summand vanishes. -/
theorem relativeModuleHomology_prod_point_hom_ext [IsSemisimpleRing k] (x : X) (n : ℕ)
    (hv : ∀ p q : ℕ, p + q = n → p ≠ 0 →
      Subsingleton (singularModuleHomology k p X) ∨ Subsingleton (relativeModuleHomology k P q))
    {V : Type} [AddCommGroup V] [Module k V]
    (f g : relativeModuleHomology k (topPairProdLeft X P) n →ₗ[k] V)
    (hfg : TopPair.singularHomologyMap (topPairProdLeftPointMap X P x) R n ≫
        ModuleCat.ofHom f =
      TopPair.singularHomologyMap (topPairProdLeftPointMap X P x) R n ≫ ModuleCat.ofHom g) :
    f = g := by
  apply relativeModuleHomology_prod_hom_ext k X P n
  intro p q h a b
  by_cases hp : p = 0
  · subst p
    have hq : q = n := by omega
    subst q
    let v := ((singularHomologyFunctor (ModuleCat.{0} k) 0).obj R).map (singularPointMap X x)
    have : IsIso v := isIso_singularHomologyMap_zero_of_pathConnected k (singularPointMap X x)
    obtain ⟨a₀, ha₀⟩ := (ModuleCat.epi_iff_surjective v).mp inferInstance a
    rw [← ha₀]
    have hn := ConcreteCategory.congr_hom
      (relativeModuleHomologyCross_naturality k (TopCat.of PUnit) P
        (singularPointMap X x) (𝟙 P) 0 n n (Nat.zero_add n)) (a₀ ⊗ₜ[k] b)
    simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      TopPair.singularHomologyMap_id, ConcreteCategory.id_apply] at hn
    rw [topPairProdLeftMap_point, TopPair.singularHomologyMap_comp,
      ConcreteCategory.comp_apply] at hn
    change relativeModuleHomologyCross k X P 0 n n (Nat.zero_add n) (v a₀ ⊗ₜ[k] b) = _ at hn
    rw [hn]
    exact ConcreteCategory.congr_hom hfg _
  · rcases hv p q h hp with ha | hb
    · have := ha
      rw [Subsingleton.elim a 0, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
    · have := hb
      rw [Subsingleton.elim b 0, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]

/-- Dropping the connected factor induces an actual homology isomorphism
under the tensor-vanishing test. -/
theorem isIso_relativeHomology_prod_snd [IsSemisimpleRing k] (x : X) (n : ℕ)
    (hv : ∀ p q : ℕ, p + q = n → p ≠ 0 →
      Subsingleton (singularModuleHomology k p X) ∨ Subsingleton (relativeModuleHomology k P q)) :
    IsIso (TopPair.singularHomologyMap (topPairProdLeftSnd X P) R n) := by
  let i := TopPair.singularHomologyMap (topPairProdLeftPointMap X P x) R n
  let p := TopPair.singularHomologyMap (topPairProdLeftSnd X P) R n
  have hip : i ≫ p = 𝟙 _ := by
    rw [← TopPair.singularHomologyMap_comp, topPairProdLeftPointMap_comp_snd,
      TopPair.singularHomologyMap_id]
  have hpi : p ≫ i = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply relativeModuleHomology_prod_point_hom_ext k X P x n hv
    change i ≫ (p ≫ i) = i ≫ 𝟙 _
    rw [← Category.assoc, hip, Category.id_comp, Category.comp_id]
  exact ⟨⟨i, hpi, hip⟩⟩
end Smoothability
