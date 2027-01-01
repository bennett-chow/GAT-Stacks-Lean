/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.InversionHomology
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeMaps
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-! # Reflection reverses the actual local integral orientation -/

public section
noncomputable section

open Set CategoryTheory DifferentialGeometry.Topology

namespace Smoothability

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A hyperplane reflection negates actual third singular homology of the unit
sphere in a four-dimensional real inner-product space. The reduced-sphere theorem
is transferred along the original natural comparison isomorphism. -/
theorem integralHomologyMap_sphere_reflection (hE : Module.finrank ℝ E = 4)
    {v : E} (hv : v ≠ 0) :
    integralSingularHomologyMap 3
      ⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
        (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩ = -LinearMap.id := by
  let F := TopCat.ofHom
    (⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
      (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩ :
        C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1))
  let e := (TauCeti.reducedSingularHomologySuccIso integralSingularCoefficients 2).app
    (TopCat.of (Metric.sphere (0 : E) 1))
  have h := (TauCeti.reducedSingularHomologySuccIso
    integralSingularCoefficients 2).hom.naturality F
  have hr := TauCeti.reducedSingularHomologyFunctor_map_reflection_unitSphereMap
    integralSingularCoefficients (n := 3) hE hv
  rw [hr] at h
  change (-𝟙 _) ≫ e.hom = e.hom ≫
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 3).obj
      integralSingularCoefficients).map F at h
  have hc : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 3).obj
      integralSingularCoefficients).map F = -𝟙 _ := by
    apply (cancel_epi e.hom).mp
    rw [← h, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, Category.comp_id]
  exact congrArg ModuleCat.Hom.hom hc

/-- The continuous ambient hyperplane reflection. -/
@[expose] def hyperplaneReflectionMap (v : E) : C(E, E) :=
  ⟨(ℝ ∙ v)ᗮ.reflection, (ℝ ∙ v)ᗮ.reflection.continuous⟩

/-- Reflection preserves the complement of the origin. -/
theorem mapsTo_hyperplaneReflection_compl_zero (v : E) :
    MapsTo (hyperplaneReflectionMap v) ({0}ᶜ : Set E) ({0}ᶜ : Set E) := by
  intro x hx h
  exact hx ((ℝ ∙ v)ᗮ.reflection.injective (h.trans (map_zero _).symm))

/-- The actual restriction of hyperplane reflection to punctured Euclidean space. -/
@[expose] def puncturedReflectionMap (v : E) : C(↥({0}ᶜ : Set E), ↥({0}ᶜ : Set E)) :=
  singularPairRestriction (hyperplaneReflectionMap v) (mapsTo_hyperplaneReflection_compl_zero v)

/-- Radial projection intertwines the punctured and unit-sphere reflections. -/
theorem radialProjection_comp_puncturedReflection (v : E) :
    (TauCeti.complSingletonHomotopyEquivSphere (0 : E)).toFun.comp (puncturedReflectionMap v) =
      (⟨(ℝ ∙ v)ᗮ.reflection.toLinearIsometry.unitSphereMap,
        (ℝ ∙ v)ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩ :
          C(Metric.sphere (0 : E) 1, Metric.sphere (0 : E) 1)).comp
        (TauCeti.complSingletonHomotopyEquivSphere (0 : E)).toFun := by
  ext x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    LinearIsometry.coe_unitSphereMap_apply,
    TauCeti.coe_complSingletonHomotopyEquivSphere_apply, sub_zero]
  change ‖(ℝ ∙ v)ᗮ.reflection (x : E)‖⁻¹ • (ℝ ∙ v)ᗮ.reflection (x : E) =
    (ℝ ∙ v)ᗮ.reflection (‖(x : E)‖⁻¹ • (x : E))
  rw [(ℝ ∙ v)ᗮ.reflection.norm_map, map_smul]

/-- Hyperplane reflection negates the third homology of actual punctured four-space. -/
theorem integralHomologyMap_puncturedReflection (hE : Module.finrank ℝ E = 4)
    {v : E} (hv : v ≠ 0) :
    integralSingularHomologyMap 3 (puncturedReflectionMap v) = -LinearMap.id := by
  let e := TauCeti.complSingletonHomotopyEquivSphere (0 : E)
  apply LinearMap.ext
  intro a
  apply (integralSingularHomologyHomotopyEquiv 3 e).injective
  change integralSingularHomologyMap 3 e.toFun
      (integralSingularHomologyMap 3 (puncturedReflectionMap v) a) =
    integralSingularHomologyMap 3 e.toFun (-a)
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
  rw [radialProjection_comp_puncturedReflection, integralSingularHomologyMap_comp,
    integralHomologyMap_sphere_reflection hE hv, LinearMap.comp_apply,
    LinearMap.neg_apply, LinearMap.id_apply, map_neg]

/-- On actual local integral homology at the origin, a hyperplane reflection
negates every degree-four class. This is a statement about the original pair map. -/
theorem integralLocalHomologyMap_reflection (hE : Module.finrank ℝ E = 4)
    {v : E} (hv : v ≠ 0) (a : integralRelativeHomology 4 ({0}ᶜ : Set E)) :
    integralRelativeHomologyMap 4 (hyperplaneReflectionMap v)
      (mapsTo_hyperplaneReflection_compl_zero v) a = -a := by
  apply (integralRelativeConnectingEquivOfContractible 3 (by omega)
    ({0}ᶜ : Set E)).injective
  change integralRelativeConnecting 3 ({0}ᶜ : Set E)
    (integralRelativeHomologyMap 4 (hyperplaneReflectionMap v)
      (mapsTo_hyperplaneReflection_compl_zero v) a) =
    integralRelativeConnecting 3 ({0}ᶜ : Set E) (-a)
  have hn := LinearMap.congr_fun (integralRelativeConnecting_natural 3
    (hyperplaneReflectionMap v) (mapsTo_hyperplaneReflection_compl_zero v)) a
  change integralSingularHomologyMap 3 (puncturedReflectionMap v)
    (integralRelativeConnecting 3 ({0}ᶜ : Set E) a) = _ at hn
  rw [integralHomologyMap_puncturedReflection hE hv, LinearMap.neg_apply,
    LinearMap.id_apply] at hn
  exact hn.symm.trans (map_neg _ _).symm

end Smoothability
