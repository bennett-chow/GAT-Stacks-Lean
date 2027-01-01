/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.IntegralChainsCoefficientEvaluation
public import Smoothability.Topology.SingularIntegerHomologyNaturality
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Sphere detection of actual degree-two cohomology

The proof uses actual singular Hurewicz and the existing integral-chain
coefficient comparison. It introduces no mathematical assumptions beyond simple connectivity.
-/

public section
noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti.HurewiczOne
open scoped Topology.Homotopy

namespace Smoothability

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The actual integral Hurewicz class of the tautological sphere loop. -/
def sphereTwoHurewiczClass : singularModuleHomology ℤ 2 SphereTwo :=
  (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (TauCeti.sphereGenLoop 2)).hom 1

/-- Integral-chain evaluation respects the original continuous maps. -/
theorem integralCoefficientEvaluation_natural
    (k : Type) [CommRing k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (f : C(X, Y)) (a : singularModuleCohomology k n Y)
    (z : singularModuleHomology ℤ n X) :
    integralCoefficientEvaluation k X n (singularModuleCohomologyMap k n f a) z =
      integralCoefficientEvaluation k Y n a (singularModuleHomologyMap ℤ n f z) := by
  rw [integralCoefficientEvaluation_eq_singularModuleEvaluation,
    integralCoefficientEvaluation_eq_singularModuleEvaluation,
    singularModuleEvaluation_natural, singularHomologyIntegerCast_naturality]

variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- Simple connectivity supplies precisely the two lower homotopy groups Hurewicz needs. -/
theorem simplyConnected_lowerHomotopyTwo_subsingleton (x : X) :
    ∀ j < 2, Subsingleton (HomotopyGroup (Fin j) X x) := by
  intro j hj
  have h : j = 0 ∨ j = 1 := by omega
  rcases h with rfl | rfl
  · exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
  · exact HomotopyGroup.pi1EquivFundamentalGroup.subsingleton

/-- Every actual integral degree-two homology class is the image of one sphere class. -/
theorem singularHomologyTwo_sphere_surjective (z : singularModuleHomology ℤ 2 X) :
    ∃ f : C(SphereTwo, X),
      singularModuleHomologyMap ℤ 2 f sphereTwoHurewiczClass = z := by
  let x : X := Classical.arbitrary X
  obtain ⟨a, rfl⟩ :=
    (HomotopyGroup.bijective_hurewicz (n := 0)
      (simplyConnected_lowerHomotopyTwo_subsingleton x)).surjective z
  induction a using Quotient.inductionOn with
  | h p =>
    refine ⟨GenLoop.toSphere p, ?_⟩
    dsimp only
    rw [HomotopyGroup.hurewicz_mk]
    rw [GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp (ModuleCat.of ℤ ℤ) p]
    rfl

/-- The preceding integral homology group vanishes, so its Ext contribution vanishes. -/
theorem integralHomologyOne_projective_of_simplyConnected :
    Projective (singularModuleHomology ℤ 1 X) := by
  let x : X := Classical.arbitrary X
  have : Subsingleton (Abelianization (FundamentalGroup X x)) := by
    unfold Abelianization
    exact (QuotientGroup.mk'_surjective _).subsingleton
  have : Subsingleton (singularModuleHomology ℤ 1 X) :=
    (hurewiczHomologyAddEquiv (X := TopCat.of X) x).surjective.subsingleton
  exact (ModuleCat.isZero_of_subsingleton _).projective

/-- Equality after every actual two-sphere pullback detects actual mod-two cohomology. -/
theorem singularCohomologyTwo_eq_of_sphere_pullback
    (a b : singularModuleCohomology (ZMod 2) 2 X)
    (h : ∀ f : C(SphereTwo, X),
      singularModuleCohomologyMap (ZMod 2) 2 f a =
        singularModuleCohomologyMap (ZMod 2) 2 f b) : a = b := by
  let : Projective (singularModuleHomology ℤ 1 X) :=
    integralHomologyOne_projective_of_simplyConnected
  apply (integralCoefficientEvaluation_bijective (ZMod 2) X 1).injective
  ext z
  obtain ⟨f, rfl⟩ := singularHomologyTwo_sphere_surjective z
  rw [← integralCoefficientEvaluation_natural, ← integralCoefficientEvaluation_natural, h f]

/-- Vanishing is detected by pullback along all actual two-sphere maps. -/
theorem singularCohomologyTwo_eq_zero_iff_sphere_pullback
    (a : singularModuleCohomology (ZMod 2) 2 X) :
    a = 0 ↔ ∀ f : C(SphereTwo, X), singularModuleCohomologyMap (ZMod 2) 2 f a = 0 := by
  constructor
  · rintro rfl f
    exact map_zero _
  · intro h
    apply singularCohomologyTwo_eq_of_sphere_pullback a 0
    intro f
    rw [map_zero, h f]

/-- A nonzero original degree-two class has a nonzero pullback to an actual sphere. -/
theorem exists_sphere_pullback_ne_zero
    (a : singularModuleCohomology (ZMod 2) 2 X) (ha : a ≠ 0) :
    ∃ f : C(SphereTwo, X), singularModuleCohomologyMap (ZMod 2) 2 f a ≠ 0 := by
  classical
  by_contra! h
  exact ha ((singularCohomologyTwo_eq_zero_iff_sphere_pullback a).mpr h)

end Smoothability
