/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.CircleNegationHomology
public import Smoothability.Kummer.FreeTorusHomology
public import Smoothability.Topology.HomologyProductAction

/-! # The actual torus involution acts trivially on second homology -/

public section
noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace Smoothability.Kummer

/-- Negation on the four original period coordinates. -/
@[expose] def torusNegation : C(Torus, Torus) := ⟨Neg.neg, continuous_neg⟩

/-- Künneth naturality computes the action in every degree on the original torus. -/
theorem torusNegation_homology (k : Type) [Field k] (n : ℕ) :
    ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
      (TopCat.ofHom torusNegation) = ((-1 : ℤ) ^ n) • 𝟙 _ := by
  let f : TopCat.of PeriodCircle ⟶ TopCat.of PeriodCircle :=
    TopCat.ofHom ⟨Neg.neg, continuous_neg⟩
  have hf : ∀ m, ((singularHomologyFunctor.{0} (ModuleCat.{0} k) m).obj
      (ModuleCat.of k k)).map f = ((-1 : ℤ) ^ m) • 𝟙 _ :=
    periodCircle_neg_homology k
  have hp := singularHomologyMap_tensor_parity k f f hf hf
  have ht := singularHomologyMap_tensor_parity k (f ⊗ₘ f) (f ⊗ₘ f) hp hp n
  convert ht using 1 <;> rfl

/-- In degree two, the original torus involution induces the identity. -/
theorem torusNegation_homologyTwo (k : Type) [Field k] :
    singularModuleHomologyMap k 2 torusNegation = LinearMap.id := by
  have h := torusNegation_homology k 2
  norm_num at h
  exact congrArg ModuleCat.Hom.hom h

/-- Finite-puncturing naturality transfers this identity to the original free locus. -/
theorem freeTorusSignInvolution_homologyTwo (k : Type) [Field k] :
    singularModuleHomologyMap k 2 freeTorusSignInvolution = LinearMap.id := by
  let i : C(FreeTorus, Torus) := ContinuousMap.subtypeVal _
  have hi : i.comp freeTorusSignInvolution = torusNegation.comp i := by
    ext x : 1
    exact freeTorusSignInvolution_val x
  ext a
  apply (freeTorusHomologyEquiv k 2 (by omega)).injective
  rw [freeTorusHomologyEquiv_apply, freeTorusHomologyEquiv_apply]
  change singularModuleHomologyMap k 2 i
    (singularModuleHomologyMap k 2 freeTorusSignInvolution a) = singularModuleHomologyMap k 2 i a
  rw [← LinearMap.comp_apply, ← singularModuleHomologyMap_comp, hi,
    singularModuleHomologyMap_comp, torusNegation_homologyTwo]
  rfl

end Smoothability.Kummer
