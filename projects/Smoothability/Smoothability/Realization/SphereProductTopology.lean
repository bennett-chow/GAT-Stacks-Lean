/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.Sphere
public import Smoothability.Topology.IntegralCoefficients
public import DifferentialGeometry.Topology.Manifold.SmoothModelTransport
public import TauCeti.AlgebraicTopology.FundamentalGroup.Product
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

/-! # Smooth geometry and actual integral homology of the product of two spheres -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicTopology
open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff TensorProduct

namespace Smoothability.Realization

/-- The standard two-sphere in the bundled topological sphere model. -/
abbrev Sphere2 := TopCat.sphere.{0} 2

/-- Remove only the universe lift in the bundled sphere. -/
def sphere2Homeomorph : Sphere2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Homeomorph.ulift

instance sphere2_compactSpace : CompactSpace Sphere2 :=
  sphere2Homeomorph.symm.compactSpace

instance sphere2_t2Space : T2Space Sphere2 := sphere2Homeomorph.isEmbedding.t2Space

instance sphere2_chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sphere2 :=
  sphere2Homeomorph.isLocalHomeomorph.chartedSpaceComap

instance sphere2_isManifold : IsManifold (𝓡 2) ∞ Sphere2 :=
  sphere2Homeomorph.isLocalHomeomorph.isManifold_chartedSpaceComap

instance sphere2_simplyConnectedSpace : SimplyConnectedSpace Sphere2 := by
  let : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) (by omega)
  exact sphere2Homeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- The actual product of standard two-spheres. -/
abbrev SphereProduct := Sphere2 × Sphere2

/-- The product real chart model identified with Euclidean four-space. -/
def sphereProductModelEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] Model4 :=
  (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 2)).symm.toContinuousLinearEquiv

/-- The chart model uses the standard manifold product type tag. -/
def sphereProductChartHomeomorph :
    ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ≃ₜ Model4 :=
  sphereProductModelEquiv.toHomeomorph

instance sphereProduct_chartedSpace : ChartedSpace Model4 SphereProduct :=
  DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph sphereProductChartHomeomorph

instance sphereProduct_isManifold : IsManifold (𝓡 4) ∞ SphereProduct :=
  DifferentialGeometry.Manifold.isManifold_transHomeomorph ((𝓡 2).prod (𝓡 2)) (𝓡 4)
    sphereProductChartHomeomorph sphereProductModelEquiv (fun _ => rfl)

/-- The product has a smooth structure on its fixed topology. -/
theorem sphereProduct_smoothable : Smoothable (𝓡 4) SphereProduct := smoothable_of_isManifold

/-- Actual second integral homology of the two-sphere is infinite cyclic. -/
def sphere2HomologyTwoEquiv : integralSingularHomology 2 Sphere2 ≃ₗ[ℤ] ℤ :=
  (((TauCeti.reducedSingularHomologySuccIso.{0, 0, 1} integralSingularCoefficients 1).app
    (TopCat.sphere.{0} 2)).symm ≪≫
      TauCeti.reducedSingularHomologyTopCatSphereIso.{0, 0, 1}
        integralSingularCoefficients 2).toLinearEquiv.trans
        ULift.moduleEquiv

/-- The natural integral UCT identifies actual H² of the two-sphere with the integers. -/
def sphere2IntegralH2Equiv : IntegralH2 Sphere2 ≃ₗ[ℤ] ℤ :=
  (integralEvaluationTwoEquiv (X := Sphere2)).trans
    ((LinearEquiv.arrowCongr sphere2HomologyTwoEquiv (LinearEquiv.refl ℤ ℤ)).trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))

/-- The two-sphere has no fourth integral homology. -/
instance sphere2_homologyFour_subsingleton : Subsingleton (integralSingularHomology 4 Sphere2) := by
  apply ModuleCat.subsingleton_of_isZero
  exact (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne.{0, 0, 1}
    integralSingularCoefficients (n := 2) (k := 4) (by omega)).of_iso
    ((TauCeti.reducedSingularHomologySuccIso.{0, 0, 1} integralSingularCoefficients 3).app
      (TopCat.sphere.{0} 2)).symm

/-- Künneth computes the rank of the actual second integral homology of the product. -/
theorem sphereProduct_homologyTwo_finrank :
    Module.finrank ℤ (integralSingularHomology 2 SphereProduct) = 2 := by
  let e := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso
    integralCoefficientTensorIso).app ((TopCat.sphere.{0} 2) ⊗ (TopCat.sphere.{0} 2))).toLinearEquiv
  change Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    integralSingularCoefficients).obj ((TopCat.sphere.{0} 2) ⊗ (TopCat.sphere.{0} 2))) = 2
  rw [← e.finrank_eq]
  rw [TopCat.finrank_singularHomology_tensor]
  have hc : Module.finrank ℤ (integralSingularCoefficients : ModuleCat.{0} ℤ) = 1 :=
    (ULift.moduleEquiv : integralSingularCoefficients ≃ₗ[ℤ] ℤ).finrank_eq.trans
      (Module.finrank_self ℤ)
  norm_num [Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    ModuleCat.finrank_singularHomology_sphere, hc]

/-- The actual cohomological second Betti number of the sphere product is two. -/
theorem sphereProduct_integralH2_finrank : Module.finrank ℤ (IntegralH2 SphereProduct) = 2 := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 SphereProduct
  rw [(capTwoEquiv u hu).finrank_eq]
  exact sphereProduct_homologyTwo_finrank

end Smoothability.Realization
