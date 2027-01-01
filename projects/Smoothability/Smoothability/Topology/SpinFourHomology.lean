/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinFourQuaternion
public import Smoothability.Topology.ModuleHomology
public import Smoothability.Topology.ModuleHomologyCross
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Connected
/-! # Low original homology of the actual Spin(4) group. -/
public section
open CategoryTheory Limits AlgebraicTopology TauCeti
open scoped Quaternion TensorProduct
noncomputable section
namespace Smoothability
variable (k : Type) [CommRing k]

theorem subsingleton_quaternionUnitary_homology (n : ℕ) (hn : 0 < n) (hn3 : n ≠ 3) :
    Subsingleton (singularModuleHomology k n (unitary ℍ[ℝ])) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hz := isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of k k)
    (E := ℍ[ℝ]) (n := 3) (by exact Quaternion.finrank_eq_four) hn3
  have hs := hz.of_iso
    ((reducedSingularHomologySuccIso (ModuleCat.of k k) m).app
      (TopCat.of (Metric.sphere (0 : ℍ[ℝ]) 1))).symm
  have := ModuleCat.subsingleton_of_isZero hs
  exact (singularModuleHomologyHomeomorph k (m + 1)
    Quaternion.unitaryHomeomorphSphere).injective.subsingleton

theorem subsingleton_spinFour_homology [IsSemisimpleRing k] (n : ℕ)
    (hn : 0 < n) (hn3 : n < 3) :
    Subsingleton (singularModuleHomology k n (spinGroup (realCliffordForm 4 0))) := by
  have hp : Subsingleton (singularModuleHomology k n (unitary ℍ[ℝ] × unitary ℍ[ℝ])) := by
    have he : (LinearMap.id : singularModuleHomology k n (unitary ℍ[ℝ] × unitary ℍ[ℝ]) →ₗ[k]
        singularModuleHomology k n (unitary ℍ[ℝ] × unitary ℍ[ℝ])) = 0 := by
      apply singularModuleHomology_prod_hom_ext k n
      intro p q h a b
      by_cases hp : p = 0
      · have := subsingleton_quaternionUnitary_homology k q (by omega) (by omega)
        rw [Subsingleton.elim b 0]
        simp
      · have := subsingleton_quaternionUnitary_homology k p (by omega) (by omega)
        rw [Subsingleton.elim a 0]
        simp
    refine ⟨fun a b => ?_⟩
    have ha := LinearMap.congr_fun he a
    have hb := LinearMap.congr_fun he b
    exact ha.trans hb.symm
  exact (singularModuleHomologyHomeomorph k n
    spinFourContinuousMulEquivQuaternionUnitaryProd.toHomeomorph).injective.subsingleton

theorem pathConnectedSpace_spinFour : PathConnectedSpace (spinGroup (realCliffordForm 4 0)) :=
  CliffordAlgebra.pathConnectedSpace_realCliffordSpinGroupZero_add_two 2
end Smoothability
