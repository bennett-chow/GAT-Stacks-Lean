/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleHomology
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
public import TauCeti.CategoryTheory.Monoidal.Preadditive

/-! # Product maps acting by the degree-parity sign on actual homology -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace Smoothability

variable (k : Type) [Field k] {X Y : TopCat.{0}} (f : X ⟶ X) (g : Y ⟶ Y)

/-- Künneth naturality multiplies the parity signs on the actual homology cross products. -/
theorem singularHomologyMap_tensor_parity
    (hf : ∀ n, ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).map f = ((-1 : ℤ) ^ n) • 𝟙 _)
    (hg : ∀ n, ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj
      (ModuleCat.of k k)).map g = ((-1 : ℤ) ^ n) • 𝟙 _) (n : ℕ) :
    ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map (f ⊗ₘ g) =
      ((-1 : ℤ) ^ n) • 𝟙 _ := by
  let R := ModuleCat.of k k
  have ht : GradedObject.Monoidal.tensorHom
      (fun p => ((singularHomologyFunctor.{0} (ModuleCat.{0} k) p).obj R).map f)
      (fun q => ((singularHomologyFunctor.{0} (ModuleCat.{0} k) q).obj R).map g) n =
        ((-1 : ℤ) ^ n) • 𝟙 _ := by
    apply GradedObject.Monoidal.tensorObj_ext
    intro p q hpq
    rw [GradedObject.Monoidal.ι_tensorHom, hf, hg, zsmul_tensorHom, tensorHom_zsmul,
      id_tensorHom_id, smul_smul, ← pow_add, hpq]
    simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
  have hnat := TopCat.singularHomologyKunneth_naturality f g R R n
  rw [ht, Preadditive.zsmul_comp, Category.id_comp] at hnat
  have hprod : ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (R ⊗ R)).map
      (f ⊗ₘ g) = ((-1 : ℤ) ^ n) • 𝟙 _ := by
    apply (cancel_epi (TopCat.singularHomologyKunneth X Y R R n)).mp
    simpa only [Preadditive.comp_zsmul, Category.comp_id] using hnat.symm
  let e := (singularHomologyFunctor.{0} (ModuleCat.{0} k) n).mapIso (λ_ R)
  apply (cancel_epi ((e.app (X ⊗ Y)).hom)).mp
  have he := e.hom.naturality (f ⊗ₘ g)
  change ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (R ⊗ R)).map
    (f ⊗ₘ g) ≫ _ = _ at he
  rw [hprod, Preadditive.zsmul_comp, Category.id_comp] at he
  rw [Preadditive.comp_zsmul, Category.comp_id]
  convert he.symm using 1 <;> rfl

end Smoothability
