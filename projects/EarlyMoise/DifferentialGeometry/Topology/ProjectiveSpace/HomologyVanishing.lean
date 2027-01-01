import DifferentialGeometry.Topology.Homology.CoveringTransferExact
import DifferentialGeometry.Topology.ProjectiveSpace.SphereCovering
import DifferentialGeometry.Topology.ProjectiveSpace.EulerCharacteristic
import DifferentialGeometry.Topology.LocalDegree.SphereVanishing
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Field.ZMod

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Metric
noncomputable section
namespace DifferentialGeometry.ProjectiveSpace
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree

private def projection (d : ℕ) :
    TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ⟶
      TopCat.of (Projectivization ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :=
  TopCat.ofHom ⟨sphereProjection, continuous_sphereProjection⟩

private theorem finite_fiber (d : ℕ) (y : Projectivization ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :
    ((projection d) ⁻¹' {y}).Finite := by
  apply Set.finite_of_ncard_ne_zero
  change (sphereProjection ⁻¹' {y}).ncard ≠ 0
  rw [← Nat.card_coe_set_eq, natCard_fiber_sphereProjection]
  decide

private theorem sphere_homology_vanishes (A : ModuleCat (ZMod 2)) (d n : ℕ) (h : d < n) :
    IsZero (((TopCat.toSSet.obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))).chainComplex A).homology n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (isZero_euclideanSphere_reducedHomology A d (m + 1) (by omega)).of_iso
    (reducedSingularHomologySuccIso A _ m).symm

theorem isZero_euclideanProjective_modTwoHomology_of_lt (d n : ℕ) (h : d < n) :
    IsZero (((singularHomologyFunctor (ModuleCat (ZMod 2)) n).obj
      (ModuleCat.of (ZMod 2) (ZMod 2))).obj
        (TopCat.of (Projectivization ℝ (EuclideanSpace ℝ (Fin (d + 1)))))) := by
  let A := ModuleCat.of (ZMod 2) (ZMod 2)
  let S := singularTransferShortComplex (projection d) isCoveringMap_sphereProjection
    (finite_fiber d) (fun y => natCard_fiber_sphereProjection y) A
  have hs : S.ShortExact := singularTransferShortComplex_shortExact
    (projection d) isCoveringMap_sphereProjection (finite_fiber d)
    (fun y => natCard_fiber_sphereProjection y) A
  have hfin := (finiteHomologyType_iff_of_homeomorph (ZMod 2)
    (X := TopCat.of (Projectivization ℝ (EuclideanSpace ℝ (Fin (d + 1)))))
    (Y := TopCat.of (Projectivization ℝ (Fin (d + 1) → ℝ)))
    (euclideanCoordinateHomeomorph (d + 1))).mpr
      (finiteHomologyType_coordinateProjective (ZMod 2) (d + 1))
  obtain ⟨N, hN⟩ := hfin.2
  have hdown (k : ℕ) : IsZero (S.X₁.homology (n + k)) → IsZero (S.X₁.homology n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hz
      apply ih
      exact hz.of_iso
        (hs.δIso (n + k + 1) (n + k) rfl
          (sphere_homology_vanishes A d (n + k + 1) (by omega))
          (sphere_homology_vanishes A d (n + k) (by omega))).symm
  exact hdown (N + 1) (hN (n + (N + 1)) (by omega))

end DifferentialGeometry.ProjectiveSpace
