/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.TangentialEnergy
import HarmonicMaps.Analysis.Sobolev.WeakDifferentialIsometry

/-! # Orthogonal covariance of tangential weak energy

The actual witness, plane and center transform together, with unchanged radius.
This is one-center frame covariance, not a nonlinear change of center.
-/
open Set Metric MeasureTheory Module
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace DeGiorgi
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

/-- Tangential weak energy transforms with the image of the plane. -/
theorem weakTangentialEnergyDensity_compLinearIsometryEquiv
    (hu : ∀ j, MemW1pWitness 2 (fun x => u x j) Ω)
    (Q : E ≃ₗᵢ[ℝ] E) (P : Submodule ℝ E) (x : E) :
    weakTangentialEnergyDensity
        (fun j => (hu j).compLinearIsometryEquiv (by norm_num) Q) P x =
      weakTangentialEnergyDensity hu (P.map Q.toLinearEquiv.toLinearMap) (Q x) := by
  let b := stdOrthonormalBasis ℝ P
  let b' : OrthonormalBasis (Fin (finrank ℝ P)) ℝ
      (P.map Q.toLinearEquiv.toLinearMap) := b.map (Q.submoduleMap P)
  rw [weakTangentialEnergyDensity_eq_sum _ P b,
    weakTangentialEnergyDensity_eq_sum _ _ b']
  apply Finset.sum_congr rfl
  intro i _
  rw [weakDifferential_compLinearIsometryEquiv]
  rfl


end DeGiorgi
end
