/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.Connected
public import Smoothability.Kummer.ResolutionHomology
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-! # Homology of the actual bounded pieces and punctured vector charts -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology Set Metric
open scoped ContinuousMap

namespace Smoothability.Kummer

/-- Radial contraction of the actual punctured chart onto a sphere contained in that chart. -/
@[expose] def smallPuncturedVectorSphereHomotopyEquiv :
    SmallPuncturedVectorBall ≃ₕ sphere (0 : ℂ × ℂ) (1 / 8) :=
  ((convex_ball (0 : ℂ × ℂ) (1 / 4)).starConvex
    (mem_ball_self (by norm_num))).sphereHomotopyEquiv
      (by norm_num) (sphere_subset_ball (by norm_num)) |>.symm

/-- Positive dilation, followed by the finite-dimensional sphere comparison. -/
@[expose] def smallVectorSphereHomeomorph :
    sphere (0 : ℂ × ℂ) (1 / 8) ≃ₜ TopCat.sphere.{0} 3 := by
  let e : sphere (0 : ℂ × ℂ) (1 / 8) ≃ₜ sphere (0 : ℂ × ℂ) 1 :=
    (Homeomorph.smulOfNeZero (8 : ℝ) (by norm_num)).subtype fun z => by
      simp only [mem_sphere_iff_norm, sub_zero, Homeomorph.smulOfNeZero_apply, norm_smul]
      norm_num
      constructor <;> intro h <;> linarith
  exact e.trans ((TauCeti.sphereHomeomorphOfFinrankEq
    (E := ℂ × ℂ) (F := EuclideanSpace ℝ (Fin 4))
    (by simp [Module.finrank_prod])).trans Homeomorph.ulift.symm)

/-- The punctured chart has the homotopy type of the genuine three-sphere. -/
@[expose] def smallPuncturedVectorSphereThreeHomotopyEquiv :
    SmallPuncturedVectorBall ≃ₕ TopCat.sphere.{0} 3 :=
  smallPuncturedVectorSphereHomotopyEquiv.trans smallVectorSphereHomeomorph.toHomotopyEquiv

variable (k : Type) [CommRing k]

/-- The homology comparison is induced by the actual bounded-piece retraction. -/
@[expose] def resolutionBallHomologyTwoEquiv :
    (((singularHomologyFunctor.{0} (ModuleCat.{0} k) 2).obj (ModuleCat.of k k)).obj
      (TopCat.of resolutionBall)) ≃ₗ[k] k :=
  (resolutionBallProjectiveHomotopyEquiv.singularHomologyIso
    (ModuleCat.of k k) 2).toLinearEquiv.trans
      (TauCeti.ComplexProjectiveSpace.singularHomologyIso (A := ModuleCat.{0} k)
        (ModuleCat.of k k) (n := 1) (i := 1) (by omega)).toLinearEquiv

instance resolutionBall_homologyTwo_finite :
    Module.Finite k (((singularHomologyFunctor.{0} (ModuleCat.{0} k) 2).obj
      (ModuleCat.of k k)).obj (TopCat.of resolutionBall)) :=
  Module.Finite.equiv (resolutionBallHomologyTwoEquiv k).symm

/-- The actual attached piece contributes one second-homology generator. -/
theorem resolutionBall_homologyTwo_finrank [Nontrivial k] :
    Module.finrank k (((singularHomologyFunctor.{0} (ModuleCat.{0} k) 2).obj
      (ModuleCat.of k k)).obj (TopCat.of resolutionBall)) = 1 := by
  rw [(resolutionBallHomologyTwoEquiv k).finrank_eq, Module.finrank_self]

/-- Homology comparison for the actual source of the punctured chart's sign quotient. -/
@[expose] def smallPuncturedVectorHomologyEquiv (n : ℕ) :
    (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of SmallPuncturedVectorBall)) ≃ₗ[k]
    (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.sphere.{0} 3)) :=
  (smallPuncturedVectorSphereThreeHomotopyEquiv.singularHomologyIso
    (ModuleCat.of k k) n).toLinearEquiv

instance smallPuncturedVector_homology_free (n : ℕ) :
    Module.Free k (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of SmallPuncturedVectorBall)) :=
  Module.Free.of_equiv (smallPuncturedVectorHomologyEquiv k n).symm

instance smallPuncturedVector_homology_finite (n : ℕ) :
    Module.Finite k (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of SmallPuncturedVectorBall)) :=
  Module.Finite.equiv (smallPuncturedVectorHomologyEquiv k n).symm

/-- The punctured vector chart has no homology in positive degrees other than three. -/
theorem smallPuncturedVector_homology_subsingleton {n : ℕ} (hn : n ≠ 0) (hn' : n ≠ 3) :
    Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of SmallPuncturedVectorBall)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let e := (TauCeti.reducedSingularHomologySuccIso (ModuleCat.of k k) n).app
    (TopCat.sphere.{0} 3)
  have h := ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_reducedSingularHomologyFunctor_topCatSphere_of_ne
      (ModuleCat.of k k) hn')
  have : Subsingleton (((singularHomologyFunctor.{0} (ModuleCat.{0} k) (n + 1)).obj
      (ModuleCat.of k k)).obj (TopCat.sphere.{0} 3)) := e.symm.toLinearEquiv.injective.subsingleton
  exact (smallPuncturedVectorHomologyEquiv k (n + 1)).injective.subsingleton

end Smoothability.Kummer
