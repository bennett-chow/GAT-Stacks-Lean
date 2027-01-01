import Continuation.DeterminantThom.Calibration.Primitivity.NormedBall
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereRank
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ContractiblePairOne

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


noncomputable section
open CategoryTheory Set Metric ContinuousMap Module
open DifferentialGeometry DifferentialGeometry.Topology
open Convexity.StdSimplex
namespace IndexTheory.SpinCIndex.IntegralSimplexBoundaryPuncture

private def boundarySphere (n : ℕ) :
    Simplex.boundary (Fin (n + 2)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  Simplex.stdSimplexNormedBoundarySphereHomeomorph
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm

theorem simplexBoundaryPuncture_contractible (n : ℕ) (q : Simplex.boundary (Fin (n + 2))) :
    ContractibleSpace ({q}ᶜ : Set (Simplex.boundary (Fin (n + 2)))) := by
  let e := boundarySphere n
  let := spherePuncture_contractible (e q)
  let e' : ({q}ᶜ : Set (Simplex.boundary (Fin (n + 2)))) ≃ₜ
      ({e q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    e.subtype (fun _ => e.injective.ne_iff.symm)
  exact e'.contractibleSpace

theorem simplexBoundary_pathConnected (n : ℕ) :
    PathConnectedSpace (Simplex.boundary (Fin (n + 3))) := by
  let := unitSphere_pathConnected_of_finrank (E := EuclideanSpace ℝ (Fin (n + 2))) (by simp)
  exact (boundarySphere (n + 1)).symm.pathConnectedSpace

theorem simplexBoundary_absoluteToLocal_bijective (n k : ℕ) (hk : 0 < k)
    (q : Simplex.boundary (Fin (n + 3))) :
    Function.Bijective (integralAbsoluteToRelative k ({q}ᶜ : Set _)) := by
  let := simplexBoundaryPuncture_contractible (n + 1) q
  let := simplexBoundary_pathConnected n
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  cases j with
  | zero => exact (integralAbsoluteToRelativeOneIsoOfContractible ({q}ᶜ : Set
    _)).toLinearEquiv.bijective
  | succ j => exact (integralAbsoluteToRelativeIsoOfContractible j ({q}ᶜ : Set
    _)).toLinearEquiv.bijective

end IndexTheory.SpinCIndex.IntegralSimplexBoundaryPuncture
