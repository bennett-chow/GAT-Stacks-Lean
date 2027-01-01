/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ReflectionHomology

/-! # Negation preserves the actual local orientation in real dimension four -/

public section
noncomputable section

open Set CategoryTheory DifferentialGeometry.Topology

namespace Smoothability

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual antipodal map on the three-sphere acts identically on its third homology. -/
theorem integralHomologyMap_sphere_negation (hE : Module.finrank ℝ E = 4) :
    integralSingularHomologyMap 3
      (⟨Neg.neg, continuous_neg⟩ : C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1)) =
      LinearMap.id := by
  let F := TopCat.ofHom
    (⟨Neg.neg, continuous_neg⟩ : C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1))
  let e := (TauCeti.reducedSingularHomologySuccIso integralSingularCoefficients 2).app
    (TopCat.of (Metric.sphere (0 : E) 1))
  have h := (TauCeti.reducedSingularHomologySuccIso
    integralSingularCoefficients 2).hom.naturality F
  have hr := TauCeti.reducedSingularHomologyFunctor_map_sphere_neg
    integralSingularCoefficients (n := 3) hE
  norm_num only [show (-1 : ℤ) ^ (3 + 1) = 1 by norm_num, one_smul] at hr
  rw [hr] at h
  change (𝟙 _) ≫ e.hom = e.hom ≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 3).obj
      integralSingularCoefficients).map F at h
  have hc : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 3).obj
      integralSingularCoefficients).map F = 𝟙 _ := by
    apply (cancel_epi e.hom).mp
    rw [← h, Category.id_comp, Category.comp_id]
  exact congrArg ModuleCat.Hom.hom hc

omit [InnerProductSpace ℝ E] in
/-- Actual negation preserves the complement of the origin. -/
theorem mapsTo_negation_compl_zero :
    MapsTo (⟨Neg.neg, continuous_neg⟩ : C(E, E)) ({0}ᶜ : Set E) ({0}ᶜ : Set E) :=
  fun _ hx h => hx (neg_eq_zero.mp h)

/-- Actual negation of punctured real four-space. -/
@[expose] def puncturedNegationMap : C(↥({0}ᶜ : Set E), ↥({0}ᶜ : Set E)) :=
  singularPairRestriction (⟨Neg.neg, continuous_neg⟩ : C(E, E))
    mapsTo_negation_compl_zero

theorem radialProjection_comp_puncturedNegation :
    (TauCeti.complSingletonHomotopyEquivSphere (0 : E)).toFun.comp puncturedNegationMap =
      (⟨Neg.neg, continuous_neg⟩ :
        C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1)).comp
        (TauCeti.complSingletonHomotopyEquivSphere (0 : E)).toFun := by
  ext x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    TauCeti.coe_complSingletonHomotopyEquivSphere_apply, coe_neg_sphere, sub_zero,
    puncturedNegationMap, singularPairRestriction]
  change ‖-(x : E)‖⁻¹ • -(x : E) = -(‖(x : E)‖⁻¹ • (x : E))
  rw [norm_neg, smul_neg]

/-- Actual negation acts identically on the third homology of punctured four-space. -/
theorem integralHomologyMap_puncturedNegation (hE : Module.finrank ℝ E = 4) :
    integralSingularHomologyMap 3 (puncturedNegationMap (E := E)) = LinearMap.id := by
  let e := TauCeti.complSingletonHomotopyEquivSphere (0 : E)
  apply LinearMap.ext
  intro a
  apply (integralSingularHomologyHomotopyEquiv 3 e).injective
  change integralSingularHomologyMap 3 e.toFun
      (integralSingularHomologyMap 3 puncturedNegationMap a) =
    integralSingularHomologyMap 3 e.toFun a
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp,
    radialProjection_comp_puncturedNegation, integralSingularHomologyMap_comp,
    integralHomologyMap_sphere_negation hE, LinearMap.comp_apply, LinearMap.id_apply]

/-- The actual local degree of negation in dimension four is plus one. -/
theorem integralLocalHomologyMap_negation (hE : Module.finrank ℝ E = 4)
    (a : integralRelativeHomology 4 ({0}ᶜ : Set E)) :
    integralRelativeHomologyMap 4 (⟨Neg.neg, continuous_neg⟩ : C(E, E))
      mapsTo_negation_compl_zero a = a := by
  apply (integralRelativeConnectingEquivOfContractible 3 (by omega)
    ({0}ᶜ : Set E)).injective
  have hn := LinearMap.congr_fun (integralRelativeConnecting_natural 3
    (⟨Neg.neg, continuous_neg⟩ : C(E, E)) mapsTo_negation_compl_zero) a
  change integralSingularHomologyMap 3 puncturedNegationMap
    (integralRelativeConnecting 3 ({0}ᶜ : Set E) a) = _ at hn
  rw [integralHomologyMap_puncturedNegation hE, LinearMap.id_apply] at hn
  exact hn.symm

end Smoothability
