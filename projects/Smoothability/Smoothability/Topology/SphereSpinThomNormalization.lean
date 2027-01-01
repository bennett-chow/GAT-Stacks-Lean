/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SphereMetricBundleCode
public import Smoothability.Topology.SphereTrivialMetricReference
public import Smoothability.Realization.ProjectivePlaneSphereMetricReference

/-! # Original rank-four Spin and Thom-square normalization on the two-sphere

The references are constructed original bundles: the trivial rank-four bundle
and an actual continuous sphere pullback of the projective-plane tangent bundle.
They have different Thom-square vanishing, so their two-valued comparison codes
are different. Every presented bundle has one of these two codes. The proved
equal-code transports preserve both original invariants, without a converse
classification theorem or any assumption that the chosen code is independent
of its presentation. The sphere is the original Euclidean unit sphere, and all
obstructions use its standard real two-dimensional charted model.
-/

public section
noncomputable section
open Bundle Set TauCeti TopologicalSpace IndexTheory.Donaldson
open scoped Bundle Manifold

namespace Smoothability

/-- Two distinct values exhaust the actual two-element code type. -/
private theorem sphereBundleCode_eq_or_eq
    (c z n : Multiplicative (ZMod 2)) (hzn : z ≠ n) : c = z ∨ c = n := by
  by_cases hcz : c = z
  · exact Or.inl hcz
  · right
    apply Multiplicative.toAdd.injective
    apply ZMod.val_injective 2
    have hc : c.toAdd.val < 2 := ZMod.val_lt c.toAdd
    have hz : z.toAdd.val < 2 := ZMod.val_lt z.toAdd
    have hn : n.toAdd.val < 2 := ZMod.val_lt n.toAdd
    have hczv : c.toAdd.val ≠ z.toAdd.val := fun h =>
      hcz (Multiplicative.toAdd.injective (ZMod.val_injective 2 h))
    have hznv : z.toAdd.val ≠ n.toAdd.val := fun h =>
      hzn (Multiplicative.toAdd.injective (ZMod.val_injective 2 h))
    omega

local notation "TCP²" => (TangentSpace (𝓡 4) : Realization.ProjectivePlane → Type)

/-- The reference pullback uses exactly the original tangent fibre groups. -/
local instance sphereReferencePullbackAddCommGroupFamily
    (f : C(Sphere2, Realization.ProjectivePlane)) :
    ∀ x, AddCommGroup (((⇑f) *ᵖ TCP²) x) :=
  fun x => inferInstanceAs (AddCommGroup (TCP² (f x)))

/-- The reference pullback uses exactly the original tangent real modules. -/
local instance sphereReferencePullbackModuleFamily
    (f : C(Sphere2, Realization.ProjectivePlane)) :
    ∀ x, Module ℝ (((⇑f) *ᵖ TCP²) x) :=
  fun x => inferInstanceAs (Module ℝ (TCP² (f x)))

namespace OrientedMetricBundleChart

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : Sphere2 → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℝ F E]
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {ι : Type} (U : ι → Opens Sphere2) (hU : ⋃ i, (U i : Set Sphere2) = univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set Sphere2) ⊆ (e i).chart.baseSet)

local notation "g" => transitionCochain U e he
local notation "hg" => transitionCochain_isCocycle U e he

/-- For an actual normalized original rank-four vector bundle on the sphere,
the canonical original Thom square vanishes exactly when its actual constructed
Spin transition obstruction vanishes. The two reference bundles and their
normalizations are constructed internally. -/
theorem relativeSqTwoFour_modTwoThomClass_eq_zero_iff_sphereSpinObstruction_eq_zero
    (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) = 0 ↔
      manifoldSpinTransitionObstruction (EuclideanSpace ℝ (Fin 2)) U 4 g hg hU = 0 := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  obtain ⟨fN, gN, oN, UN, eN, heN, hUN, hSqN, hON⟩ :=
    Realization.exists_sphere_projectivePlane_pullback_metric_reference
  have hFN : Module.finrank ℝ Model4 = 4 := by simp [Model4]
  let cN : Multiplicative (ZMod 2) := spinFourSphereBundleCode UN hUN
    (transitionCochain UN eN heN) (transitionCochain_isCocycle UN eN heN)
  let c : Multiplicative (ZMod 2) := spinFourSphereBundleCode U hU g hg
  have hZN : SphereTrivialMetricReference.code ≠ cN := by
    intro hcodes
    have hsq := relativeSqTwoFour_modTwoThomClass_eq_zero_iff_of_sphereBundleCode_eq
      SphereTrivialMetricReference.cover SphereTrivialMetricReference.isCover UN hUN
      SphereTrivialMetricReference.charts eN SphereTrivialMetricReference.chartContains heN
      SphereTrivialMetricReference.rank hFN hcodes
    exact hSqN (hsq.mp SphereTrivialMetricReference.thomSqTwo_eq_zero)
  rcases sphereBundleCode_eq_or_eq c SphereTrivialMetricReference.code cN hZN with hZ | hN
  · have hsq := relativeSqTwoFour_modTwoThomClass_eq_zero_iff_of_sphereBundleCode_eq
      U hU SphereTrivialMetricReference.cover SphereTrivialMetricReference.isCover
      e SphereTrivialMetricReference.charts he SphereTrivialMetricReference.chartContains
      hF SphereTrivialMetricReference.rank hZ
    have ho := manifoldSpinTransitionObstruction_eq_of_transitionSphereBundleCode_eq
      U hU SphereTrivialMetricReference.cover SphereTrivialMetricReference.isCover
      e SphereTrivialMetricReference.charts he SphereTrivialMetricReference.chartContains hZ
    constructor
    · intro _
      exact ho.trans SphereTrivialMetricReference.obstruction_eq_zero
    · intro _
      exact hsq.mpr SphereTrivialMetricReference.thomSqTwo_eq_zero
  · have hsq := relativeSqTwoFour_modTwoThomClass_eq_zero_iff_of_sphereBundleCode_eq
      U hU UN hUN e eN he heN hF hFN hN
    have ho := manifoldSpinTransitionObstruction_eq_of_transitionSphereBundleCode_eq
      U hU UN hUN e eN he heN hN
    constructor
    · intro hzero
      exact False.elim (hSqN (hsq.mp hzero))
    · intro hzero
      exact False.elim (hON (ho.symm.trans hzero))

end OrientedMetricBundleChart
end Smoothability
