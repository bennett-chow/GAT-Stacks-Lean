/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.RelativeProductHomology
/-! # Original relative cohomology comparison in one degree over a field. -/
public section
open CategoryTheory
noncomputable section
namespace Smoothability
variable (K : Type) [Field K] {P Q : TopPair.{0}}
local notation "R" => ModuleCat.of K K

theorem isIso_relativeCohomologyMap_of_homology_iso (f : P ⟶ Q) (n : ℕ)
    [IsIso (TopPair.singularHomologyMap f R n)] :
    IsIso (TopPair.singularCohomologyMap («R» := R) (k := K) (M := R) f n) := by
  let h := TopPair.singularHomologyMap f R n
  have hb := (ConcreteCategory.isIso_iff_bijective h).mp inferInstance
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro a b hab
    apply (relativeModuleEvaluationEquiv K Q n).injective
    simp only [relativeModuleEvaluationEquiv_apply]
    ext z
    obtain ⟨w, rfl⟩ := hb.2 z
    change relativeModuleEvaluation K Q n a (h w) = relativeModuleEvaluation K Q n b (h w)
    rw [← relativeModuleEvaluation_natural, ← relativeModuleEvaluation_natural, hab]
  · intro a
    let b := (relativeModuleEvaluationEquiv K Q n).symm
      ((relativeModuleEvaluation K P n a).comp (inv h).hom)
    refine ⟨b, ?_⟩
    apply (relativeModuleEvaluationEquiv K P n).injective
    simp only [relativeModuleEvaluationEquiv_apply]
    ext z
    change relativeModuleEvaluation K P n (TopPair.singularCohomologyMap f n b) z =
      relativeModuleEvaluation K P n a z
    rw [relativeModuleEvaluation_natural]
    have he := LinearMap.congr_fun ((relativeModuleEvaluationEquiv K Q n).apply_symm_apply
      ((relativeModuleEvaluation K P n a).comp (inv h).hom)) (h z)
    simp only [relativeModuleEvaluationEquiv_apply] at he
    change relativeModuleEvaluation K Q n b (h z) =
      relativeModuleEvaluation K P n a ((inv h) (h z)) at he
    rw [he]
    exact congrArg (relativeModuleEvaluation K P n a)
      (ConcreteCategory.congr_hom (IsIso.hom_inv_id h) z)
end Smoothability
