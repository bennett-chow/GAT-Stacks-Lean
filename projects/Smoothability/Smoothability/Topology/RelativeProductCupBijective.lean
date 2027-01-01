/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeProductCupEvaluation

/-! # Bijectivity of the original local degree-four projection cup

This is a finite-degree algebra statement for an actual topological product pair. A normalized
spanning relative four-cycle and the displayed off-degree homology vanishing are explicit
hypotheses. Evaluation on cross products constructs an inverse to the original projection cup.
No assertion is made here that a given fiber pair satisfies these hypotheses.
-/

public section
noncomputable section

open CategoryTheory AlgebraicTopology
open scoped TensorProduct

namespace Smoothability.RelativeProductCupBijective

variable (K : Type) [Field K] (X : TopCat.{0}) (P : TopPair.{0})

local notation "Rₖ" => ModuleCat.of K K

/-- Evaluation on cross products with a fixed relative four-cycle, followed by field UCT. -/
@[expose] def relativeProductFourSlant (q : ℕ) (z : relativeModuleHomology K P 4)
    (c : (topPairProdLeft X P).singularCohomology Rₖ K Rₖ (4 + q)) :
    X.singularCohomology Rₖ K Rₖ q :=
  (singularModuleEvaluationEquiv q K (X := X)).symm
    ((relativeModuleEvaluation K (topPairProdLeft X P) (4 + q) c).comp
      ((relativeModuleHomologyCross K X P q 4 (4 + q) (by omega)).comp
        ((TensorProduct.mk K (singularModuleHomology K q X)
          (relativeModuleHomology K P 4)).flip z)))

/-- The inverse candidate has the required actual evaluation on every base homology class. -/
theorem relativeProductFourSlant_evaluation (q : ℕ) (z : relativeModuleHomology K P 4)
    (c : (topPairProdLeft X P).singularCohomology Rₖ K Rₖ (4 + q))
    (b : singularModuleHomology K q X) :
    singularModuleEvaluation K q (relativeProductFourSlant K X P q z c) b =
      relativeModuleEvaluation K (topPairProdLeft X P) (4 + q) c
        (relativeModuleHomologyCross K X P q 4 (4 + q) (by omega) (b ⊗ₜ[K] z)) := by
  rw [← singularModuleEvaluationEquiv_apply]
  exact LinearMap.congr_fun
    ((singularModuleEvaluationEquiv q K (X := X)).apply_symm_apply _) b

/-- The original projection cup is bijective when the relative degree-four factor is
normalized and spans, and all other relevant relative homology degrees vanish. -/
theorem relativeSingularCup_projection_bijective_four (q : ℕ)
    (u : P.singularCohomology Rₖ K Rₖ 4) (z : relativeModuleHomology K P 4)
    (huz : relativeModuleEvaluation K P 4 u z = 1)
    (hz : Submodule.span K ({z} : Set (relativeModuleHomology K P 4)) = ⊤)
    (hP : ∀ j ≤ q + 4, j ≠ 4 → Subsingleton (relativeModuleHomology K P j)) :
    Function.Bijective (fun a : X.singularCohomology Rₖ K Rₖ q =>
      relativeSingularCup K (topPairProdLeft X P) 4 q (4 + q) rfl
        (TopPair.singularCohomologyMap (topPairProdLeftSnd X P) 4 u)
        (TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.fst : C(X × P.fst, X))) q a)) := by
  let Φ := fun a : X.singularCohomology Rₖ K Rₖ q =>
    relativeSingularCup K (topPairProdLeft X P) 4 q (4 + q) rfl
      (TopPair.singularCohomologyMap (topPairProdLeftSnd X P) 4 u)
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (ContinuousMap.fst : C(X × P.fst, X))) q a)
  change Function.Bijective Φ
  have hΦ (a : X.singularCohomology Rₖ K Rₖ q)
      (b : singularModuleHomology K q X) (w : relativeModuleHomology K P 4) :
      relativeModuleEvaluation K (topPairProdLeft X P) (4 + q) (Φ a)
          (relativeModuleHomologyCross K X P q 4 (4 + q) (by omega) (b ⊗ₜ[K] w)) =
        singularModuleEvaluation K q a b * relativeModuleEvaluation K P 4 u w :=
    RelativeProductAlexanderWhitney.relativeModuleEvaluation_projection_cup_cross_four
      K X P q (4 + q) (by omega) u a b w
  have hleft : Function.LeftInverse (relativeProductFourSlant K X P q z) Φ := by
    intro a
    apply (singularModuleEvaluationEquiv q K (X := X)).injective
    ext b
    simp only [singularModuleEvaluationEquiv_apply]
    rw [relativeProductFourSlant_evaluation, hΦ, huz, mul_one]
  have hright : Function.RightInverse (relativeProductFourSlant K X P q z) Φ := by
    intro c
    apply relativeModuleCohomology_prod_ext K X P (4 + q)
    intro i j hij b w
    by_cases hj : j = 4
    · subst j
      have hi : i = q := by omega
      subst i
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp
        (show w ∈ Submodule.span K ({z} : Set (relativeModuleHomology K P 4)) by
          rw [hz]
          trivial)
      simp only [TensorProduct.tmul_smul, map_smul]
      rw [hΦ, huz, mul_one, relativeProductFourSlant_evaluation]
    · let := hP j (by omega) hj
      simp only [Subsingleton.elim w 0, TensorProduct.tmul_zero, map_zero]
  exact ⟨hleft.injective, hright.surjective⟩

end Smoothability.RelativeProductCupBijective
