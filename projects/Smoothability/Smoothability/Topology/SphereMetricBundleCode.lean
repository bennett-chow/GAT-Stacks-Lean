/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinFourSphereCode
public import Smoothability.Topology.RefinedPrincipalVectorComparison
public import Smoothability.Topology.SpinPrincipalMapInvariance
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # Equal sphere codes preserve original Thom squares and Spin obstructions

The two original rank-four bundles may have different models, fibres, metrics,
orientations and open chart covers. Equal comparison codes supply an actual
equivariant principal homeomorphism over the original sphere. The established
principal/vector comparison transports the original Thom classes and squares.
The independently constructed singular Spin obstruction is preserved by the
same genuine principal map. No converse or independence of the chosen code is
asserted. Both obstruction classes use the same standard real sphere atlas.
-/

public section
noncomputable section
open Bundle CategoryTheory TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability

local notation "SO₄" => QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)

/-- Equality of the comparison codes preserves the constructed original Spin
obstruction on the standard two-sphere, even for distinct original covers. -/
theorem manifoldSpinTransitionObstruction_eq_of_sphereBundleCode_eq
    {ι κ : Type}
    (U : ι → Opens Sphere2) (hU : ⋃ i, (U i : Set Sphere2) = Set.univ)
    (V : κ → Opens Sphere2) (hV : ⋃ i, (V i : Set Sphere2) = Set.univ)
    (g : CechContinuousCochain (fun i => (U i : Set Sphere2)) SO₄ 1)
    (hg : IsCechOneCocycle (fun i => (U i : Set Sphere2)) g)
    (h : CechContinuousCochain (fun i => (V i : Set Sphere2)) SO₄ 1)
    (hh : IsCechOneCocycle (fun i => (V i : Set Sphere2)) h)
    (hc : spinFourSphereBundleCode U hU g hg = spinFourSphereBundleCode V hV h hh) :
    manifoldSpinTransitionObstruction (EuclideanSpace ℝ (Fin 2)) U 4 g hg hU =
      manifoldSpinTransitionObstruction (EuclideanSpace ℝ (Fin 2)) V 4 h hh hV := by
  obtain ⟨A, hproj, hact⟩ :=
    spinFourSphereBundleCode_eq_imp_homeomorph U hU g hg V hV h hh hc
  exact manifoldSpinTransitionObstruction_eq_of_principalMap (EuclideanSpace ℝ (Fin 2))
    U hU V hV 4 g hg h hh ⟨A, A.continuous⟩ hproj hact

namespace OrientedMetricBundleChart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E : Sphere2 → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {E' : Sphere2 → Type} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)]
  [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {P' : ∀ x, QuadraticForm ℝ (E' x)} {oE' : ∀ x, Orientation ℝ (E' x) (Fin 4)}
  {ι κ : Type}
  (U : ι → Opens Sphere2) (hU : ⋃ i, (U i : Set Sphere2) = Set.univ)
  (V : κ → Opens Sphere2) (hV : ⋃ i, (V i : Set Sphere2) = Set.univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (f : κ → OrientedMetricBundleChart F' E' P' oE')
  (he : ∀ i, (U i : Set Sphere2) ⊆ (e i).chart.baseSet)
  (hf : ∀ j, (V j : Set Sphere2) ⊆ (f j).chart.baseSet)

local notation "g" => transitionCochain U e he
local notation "h" => transitionCochain V f hf
local notation "hg" => transitionCochain_isCocycle U e he
local notation "hh" => transitionCochain_isCocycle V f hf

/-- Equal codes of the actual normalized original chart transitions preserve
the original singular Spin obstruction, computed in the same sphere atlas. -/
theorem manifoldSpinTransitionObstruction_eq_of_transitionSphereBundleCode_eq
    (hc : spinFourSphereBundleCode U hU g hg = spinFourSphereBundleCode V hV h hh) :
    manifoldSpinTransitionObstruction (EuclideanSpace ℝ (Fin 2)) U 4 g hg hU =
      manifoldSpinTransitionObstruction (EuclideanSpace ℝ (Fin 2)) V 4 h hh hV :=
  Smoothability.manifoldSpinTransitionObstruction_eq_of_sphereBundleCode_eq
    U hU V hV g hg h hh hc

variable [VectorBundle ℝ F E] [VectorBundle ℝ F' E']

/-- Equal codes of the actual original chart transitions preserve and reflect
vanishing of the canonical original rank-four Thom square. The model linear
equivalence is derived from the ranks; the genuine vector/Thom transport is
constructed from the actual equivariant principal homeomorphism. -/
theorem relativeSqTwoFour_modTwoThomClass_eq_zero_iff_of_sphereBundleCode_eq
    (hF : Module.finrank ℝ F = 4) (hF' : Module.finrank ℝ F' = 4)
    (hc : spinFourSphereBundleCode U hU g hg = spinFourSphereBundleCode V hV h hh) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    let : FiniteDimensional ℝ F' := .of_finrank_pos (by rw [hF']; decide)
    relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) = 0 ↔
      relativeSqTwoFour (thomPair F' E') (hF' ▸ modTwoThomClass F' E') = 0 := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  let : FiniteDimensional ℝ F' := .of_finrank_pos (by rw [hF']; decide)
  let a : F ≃ₗ[ℝ] F' := LinearEquiv.ofFinrankEq F F' (hF.trans hF'.symm)
  obtain ⟨A, hproj, hact⟩ :=
    spinFourSphereBundleCode_eq_imp_homeomorph U hU g hg V hV h hh hc
  exact principalThomPairIsoOfCovers_relativeSqTwoFour_modTwoThomClass_eq_zero_iff
    U hU V hV e f he hf ⟨A, A.continuous⟩ hproj hact a hF

end OrientedMetricBundleChart
end Smoothability
