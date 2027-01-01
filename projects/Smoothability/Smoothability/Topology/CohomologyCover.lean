/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MayerVietorisSplitting
public import IndexTheory.Donaldson.IntegralEvaluation

/-! # Actual integral cohomology restrictions for a two-set cover -/

public section

noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

universe u
variable {X : Type u} [TopologicalSpace X]

/-- Restrict an integral cohomology class to both members of a cover. -/
@[expose] def cohomologyCoverRestriction (U V : Set X) (n : ℕ) :
    integralSingularCohomology n X →ₗ[ℤ]
      (integralSingularCohomology n U × integralSingularCohomology n V) :=
  intLinearMapOfAdd
    ((integralSingularCohomologyMap n (ContinuousMap.subtypeVal U)).toAddMonoidHom.prod
      (integralSingularCohomologyMap n (ContinuousMap.subtypeVal V)).toAddMonoidHom)

@[simp]
theorem cohomologyCoverRestriction_apply (U V : Set X) (n : ℕ)
    (a : integralSingularCohomology n X) :
    cohomologyCoverRestriction U V n a =
      (integralSingularCohomologyMap n (ContinuousMap.subtypeVal U) a,
        integralSingularCohomologyMap n (ContinuousMap.subtypeVal V) a) := rfl

/-- Actual H² restriction is bijective when Mayer–Vietoris splits H₂ and the
three degree-two universal coefficient maps have no H₁ obstruction. -/
theorem integralH2CoverRestriction_bijective {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [Subsingleton (integralSingularHomology 1 X)]
    [Subsingleton (integralSingularHomology 1 U)]
    [Subsingleton (integralSingularHomology 1 V)]
    [Subsingleton (integralSingularHomology 1 ↥(U ∩ V))]
    [Subsingleton (integralSingularHomology 2 ↥(U ∩ V))] :
    Function.Bijective (cohomologyCoverRestriction U V 2) := by
  let E := homologyCoverEquiv hU hV hUV 1
  let ex := integralEvaluationTwoEquivOfH1Zero (X := X) (fun c => Subsingleton.elim c 0)
  let eu := integralEvaluationTwoEquivOfH1Zero (X := U) (fun c => Subsingleton.elim c 0)
  let ev := integralEvaluationTwoEquivOfH1Zero (X := V) (fun c => Subsingleton.elim c 0)
  constructor
  · intro a b hab
    apply ex.injective
    ext c
    obtain ⟨⟨cu, cv⟩, rfl⟩ := E.surjective c
    have hu := congrArg Prod.fst hab
    have hv := congrArg Prod.snd hab
    change integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal U) a =
      integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal U) b at hu
    change integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal V) a =
      integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal V) b at hv
    change capEvaluationLinearMap 2 a (E (cu, cv)) = capEvaluationLinearMap 2 b (E (cu, cv))
    simp only [E, homologyCoverEquiv_apply, homologyCoverInclusion_apply, map_add,
      ← capEvaluationLinearMap_natural, hu, hv]
  · rintro ⟨a, b⟩
    let F : (integralSingularHomology 2 U × integralSingularHomology 2 V) →ₗ[ℤ] ℤ :=
      intLinearMapOfAdd ((eu a).toAddMonoidHom.coprod (ev b).toAddMonoidHom)
    let l := F.comp E.symm.toLinearMap
    obtain ⟨c, hc⟩ := (capEvaluation_surjective (X := X) 2) l
    refine ⟨c, Prod.ext ?_ ?_⟩
    · apply eu.injective
      ext d
      change capEvaluationLinearMap 2
        (integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal U) c) d = eu a d
      rw [capEvaluationLinearMap_natural, hc]
      have hd : integralSingularHomologyMap 2 (ContinuousMap.subtypeVal U) d = E (d, 0) := by
        simp only [E, homologyCoverEquiv_apply, homologyCoverInclusion_apply, map_zero, add_zero]
      rw [hd]
      change F (E.symm (E (d, 0))) = eu a d
      rw [E.symm_apply_apply]
      change eu a d + ev b 0 = eu a d
      rw [map_zero, add_zero]
    · apply ev.injective
      ext d
      change capEvaluationLinearMap 2
        (integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal V) c) d = ev b d
      rw [capEvaluationLinearMap_natural, hc]
      have hd : integralSingularHomologyMap 2 (ContinuousMap.subtypeVal V) d = E (0, d) := by
        simp only [E, homologyCoverEquiv_apply, homologyCoverInclusion_apply, map_zero, zero_add]
      rw [hd]
      change F (E.symm (E (0, d))) = ev b d
      rw [E.symm_apply_apply]
      change eu a 0 + ev b d = ev b d
      rw [map_zero, zero_add]

/-- The integral H² decomposition, retaining the two actual restrictions. -/
@[expose] def integralH2CoverEquiv {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [Subsingleton (integralSingularHomology 1 X)]
    [Subsingleton (integralSingularHomology 1 U)]
    [Subsingleton (integralSingularHomology 1 V)]
    [Subsingleton (integralSingularHomology 1 ↥(U ∩ V))]
    [Subsingleton (integralSingularHomology 2 ↥(U ∩ V))] :
    IntegralH2 X ≃ₗ[ℤ] (IntegralH2 U × IntegralH2 V) :=
  LinearEquiv.ofBijective _ (integralH2CoverRestriction_bijective hU hV hUV)

@[simp]
theorem integralH2CoverEquiv_apply {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [Subsingleton (integralSingularHomology 1 X)]
    [Subsingleton (integralSingularHomology 1 U)]
    [Subsingleton (integralSingularHomology 1 V)]
    [Subsingleton (integralSingularHomology 1 ↥(U ∩ V))]
    [Subsingleton (integralSingularHomology 2 ↥(U ∩ V))]
    (a : IntegralH2 X) :
    integralH2CoverEquiv hU hV hUV a = cohomologyCoverRestriction U V 2 a := rfl

/-- Reconstruction gives back the prescribed class on the first open piece. -/
@[simp]
theorem integralH2CoverEquiv_symm_left {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [Subsingleton (integralSingularHomology 1 X)]
    [Subsingleton (integralSingularHomology 1 U)]
    [Subsingleton (integralSingularHomology 1 V)]
    [Subsingleton (integralSingularHomology 1 ↥(U ∩ V))]
    [Subsingleton (integralSingularHomology 2 ↥(U ∩ V))]
    (a : IntegralH2 U) (b : IntegralH2 V) :
    integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal U)
      ((integralH2CoverEquiv hU hV hUV).symm (a, b)) = a :=
  congrArg Prod.fst ((integralH2CoverEquiv hU hV hUV).apply_symm_apply (a, b))

/-- Reconstruction gives back the prescribed class on the second open piece. -/
@[simp]
theorem integralH2CoverEquiv_symm_right {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    [Subsingleton (integralSingularHomology 1 X)]
    [Subsingleton (integralSingularHomology 1 U)]
    [Subsingleton (integralSingularHomology 1 V)]
    [Subsingleton (integralSingularHomology 1 ↥(U ∩ V))]
    [Subsingleton (integralSingularHomology 2 ↥(U ∩ V))]
    (a : IntegralH2 U) (b : IntegralH2 V) :
    integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal V)
      ((integralH2CoverEquiv hU hV hUV).symm (a, b)) = b :=
  congrArg Prod.snd ((integralH2CoverEquiv hU hV hUV).apply_symm_apply (a, b))

end Smoothability
