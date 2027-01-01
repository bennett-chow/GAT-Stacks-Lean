/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.SphereProductTopology
public import Smoothability.Topology.CohomologyProduct
public import Smoothability.LinearAlgebra.BilinearForm.HyperbolicBasis
public import Smoothability.LinearAlgebra.IntegralLattice.HyperbolicSplitting

/-! # The actual sphere product realizes the integral hyperbolic plane -/

public section

noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.Realization

/-- Product coordinates in the two actual cyclic cohomology groups. -/
@[expose] def sphere2CohomologyProductEquiv :
    (IntegralH2 Sphere2 × IntegralH2 Sphere2) ≃ₗ[ℤ] ℤ × ℤ :=
  (sphere2IntegralH2Equiv.toAddEquiv.prodCongr
    sphere2IntegralH2Equiv.toAddEquiv).toIntLinearEquiv

/-- The two projection pullbacks are an integral basis map. The section retraction
and equal finite ranks rule out a finite-index defect. -/
theorem sphereProduct_projection_bijective :
    Function.Bijective (cohomologyProductPullback (X := Sphere2) (Y := Sphere2) 2) := by
  let x : Sphere2 := Classical.choice inferInstance
  let F := cohomologyProductPullback (X := Sphere2) (Y := Sphere2) 2
  let G := cohomologyProductRestriction 2 x x
  let E := sphere2CohomologyProductEquiv
  let := integralH2_finite_of_closed_simplyConnected SphereProduct
  let := integralH2_free_of_closed_simplyConnected SphereProduct
  let : Module.Finite ℤ (IntegralH2 Sphere2 × IntegralH2 Sphere2) := Module.Finite.equiv E.symm
  let : Module.Free ℤ (IntegralH2 Sphere2 × IntegralH2 Sphere2) := Module.Free.of_equiv E.symm
  have hGF : Function.LeftInverse G F := fun a =>
    LinearMap.congr_fun (cohomologyProductRestriction_pullback 2 (by omega) x x) a
  have hG : Function.Bijective G :=
    OrzechProperty.bijective_of_surjective_of_finrank_le G hGF.surjective (by
      rw [sphereProduct_integralH2_finrank, E.finrank_eq]
      simp)
  exact ⟨hGF.injective, fun a => ⟨G a, hG.injective (hGF (G a))⟩⟩

/-- Actual integral H² coordinates whose inverse consists of projection pullbacks. -/
@[expose] def sphereProductIntegralH2Equiv : IntegralH2 SphereProduct ≃ₗ[ℤ] ℤ × ℤ :=
  (LinearEquiv.ofBijective _ sphereProduct_projection_bijective).symm.trans
    sphere2CohomologyProductEquiv

/-- The first basis vector is pulled back from the first sphere. -/
theorem sphereProductIntegralH2Equiv_symm_one_zero :
    sphereProductIntegralH2Equiv.symm (1, 0) =
      integralSingularCohomologyMap 2 (⟨Prod.fst, continuous_fst⟩ : C(SphereProduct, Sphere2))
        (sphere2IntegralH2Equiv.symm 1) := by
  change cohomologyProductPullback 2
    (sphere2IntegralH2Equiv.symm 1, sphere2IntegralH2Equiv.symm 0) = _
  simp [cohomologyProductPullback, intLinearMapOfAdd]

/-- The second basis vector is pulled back from the second sphere. -/
theorem sphereProductIntegralH2Equiv_symm_zero_one :
    sphereProductIntegralH2Equiv.symm (0, 1) =
      integralSingularCohomologyMap 2 (⟨Prod.snd, continuous_snd⟩ : C(SphereProduct, Sphere2))
        (sphere2IntegralH2Equiv.symm 1) := by
  change cohomologyProductPullback 2
    (sphere2IntegralH2Equiv.symm 0, sphere2IntegralH2Equiv.symm 1) = _
  simp [cohomologyProductPullback, intLinearMapOfAdd]

/-- Every pullback from a two-sphere has zero self-pairing on the product. -/
theorem sphereProduct_projection_isotropic (f : C(SphereProduct, Sphere2))
    (u : integralSingularHomology 4 SphereProduct) (a : IntegralH2 Sphere2) :
    intersectionForm u (integralSingularCohomologyMap 2 f a)
      (integralSingularCohomologyMap 2 f a) = 0 := by
  rw [intersectionForm_natural]
  have h : integralSingularHomologyMap 4 f u = 0 := Subsingleton.elim _ _
  rw [h]
  simp [intersectionForm]

/-- The actual integral intersection pairing of the sphere product is hyperbolic
for either local-generator fundamental class. -/
theorem sphereProduct_intersectionForm_hyperbolic
    (u : integralSingularHomology 4 SphereProduct) (hu : IsFundamentalClass4 u) :
    Nonempty ((intersectionForm u).IsometryEquiv EvenCore.hyperbolicPlane) := by
  let := intersectionForm_isPerfPair u hu
  apply (intersectionForm u).nonempty_hyperbolic_isometry_of_isotropic_basis
    (intersectionForm_isSymm u) sphereProductIntegralH2Equiv
  · rw [sphereProductIntegralH2Equiv_symm_one_zero]
    exact sphereProduct_projection_isotropic _ u _
  · rw [sphereProductIntegralH2Equiv_symm_zero_one]
    exact sphereProduct_projection_isotropic _ u _

/-- The sphere-product lattice is even on every actual integral cohomology class. -/
theorem sphereProduct_intersectionForm_even
    (u : integralSingularHomology 4 SphereProduct) (hu : IsFundamentalClass4 u)
    (x : IntegralH2 SphereProduct) : Even (intersectionForm u x x) := by
  obtain ⟨e⟩ := sphereProduct_intersectionForm_hyperbolic u hu
  rw [← e.map_app x x, EvenCore.hyperbolicPlane_apply]
  exact ⟨(e x).1 * (e x).2, by ring⟩

/-- The actual rational intersection lattice is isometric to the standard hyperbolic lattice. -/
theorem sphereProduct_intersectionLattice_hyperbolic
    (u : integralSingularHomology 4 SphereProduct) (hu : IsFundamentalClass4 u) :
    Nonempty (TauCeti.IntegralLattice.Isometry (intersectionLattice u hu)
      TauCeti.IntegralLattice.hyperbolicPlane) := by
  obtain ⟨e⟩ := sphereProduct_intersectionForm_hyperbolic u hu
  let F := ((intersectionLatticeIsometry u hu).symm.trans e).trans
    TauCeti.IntegralLattice.hyperbolicCarrierIsometry
  exact ⟨TauCeti.IntegralLattice.Isometry.ofCarrierEquiv F.toLinearEquiv
    (fun a b => F.map_app b a)⟩

/-- The actual sphere-product intersection signature is zero. -/
theorem sphereProduct_intersectionSignature
    (u : integralSingularHomology 4 SphereProduct) (hu : IsFundamentalClass4 u) :
    intersectionSignature u hu = 0 := by
  obtain ⟨e⟩ := sphereProduct_intersectionLattice_hyperbolic u hu
  have h := e.signature_eq.trans TauCeti.IntegralLattice.hyperbolicPlane_signature
  have hp := congrArg (fun s : ℕ × ℕ × ℕ => s.1) h
  have hn := congrArg (fun s : ℕ × ℕ × ℕ => s.2.2) h
  change (intersectionLattice u hu).sigPos = 1 at hp
  change (intersectionLattice u hu).sigNeg = 1 at hn
  simp only [intersectionSignature, TauCeti.IntegralLattice.signatureNumber, hp, hn, sub_self]

/-- The orientation-free absolute signature of the actual product is zero. -/
theorem sphereProduct_absoluteIntersectionSignature :
    absoluteIntersectionSignature SphereProduct = 0 :=
  (absoluteIntersectionSignature_eq (chosenFundamentalClass4 SphereProduct)
    (chosenFundamentalClass4_isFundamental SphereProduct)).trans
      (by rw [sphereProduct_intersectionSignature]; rfl)

/-- An actual closed smooth simply connected four-manifold realizes the hyperbolic
plane on its actual singular cohomology. -/
theorem sphereProduct_realizes_hyperbolic :
    ∃ u : integralSingularHomology 4 SphereProduct, IsFundamentalClass4 u ∧
      Nonempty ((intersectionForm u).IsometryEquiv EvenCore.hyperbolicPlane) := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 SphereProduct
  exact ⟨u, hu, sphereProduct_intersectionForm_hyperbolic u hu⟩

end Smoothability.Realization
