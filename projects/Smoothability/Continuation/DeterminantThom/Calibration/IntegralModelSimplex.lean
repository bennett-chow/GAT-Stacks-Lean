import Continuation.DeterminantThom.Calibration.ModelSimplex
import Continuation.DeterminantThom.Calibration.IntegralSmoothRelativeSimplex
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalHomology

/-! Original model-simplex and calibrated determinant-class producer. -/


noncomputable section
open CategoryTheory TopologicalSpace Set Metric ContinuousMap
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralModelSimplex
open IntegralSmoothRelativeSimplex


private theorem tau_faces_avoid_point (m : ℕ) (y : Fin (m + 1) → ℝ)
    (hy : ‖y‖ < 1 / ((m : ℝ) + 1)) :
    ∀ (i : Fin (m + 2)) x, ((tauSimplex (m + 1)).face i).1 x ∈ ({y}ᶜ : Set _) := by
  intro i x hx
  have hnorm := tauMap_faceMap_norm m i x
  change tauMap (m + 1) (faceMap i x) = y at hx
  rw [hx] at hnorm
  linarith

def integralModelPointSimplex (m : ℕ) (y : Fin (m + 1) → ℝ)
    (hy : ‖y‖ < 1 / ((m : ℝ) + 1)) : integralLocalHomology (m + 1) y :=
  integralSmoothRelativeClass (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) m ({y}ᶜ : Set _)
    (tauSimplex (m + 1)) (tau_faces_avoid_point m y hy)

def integralModelSimplex (m : ℕ) : integralLocalHomology (m + 1) (0 : Fin (m + 1) → ℝ) :=
  integralModelPointSimplex m 0 (by simp only [norm_zero, one_div, inv_pos]; positivity)

end IndexTheory.SpinCIndex.IntegralModelSimplex
