import IndexTheory.SpinCIndex.Applications.IntegralRelativeRestriction
import IndexTheory.DeRham.SmoothLocalHomology
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalBallHomology

/-!
# The same positive model simplex at different points

The coefficient-one model simplex defines original integral local classes
near the origin. Actual translation to the origin carries every such
class to the SAME fixed model class. The proof uses the original relative
ball homotopy, with no real coefficients or integration. Primitivity of
the model class is a separate question and is not claimed here.
-/

noncomputable section
open CategoryTheory TopologicalSpace Set Metric ContinuousMap
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralModelSimplex
open IntegralSmoothRelativeSimplex IntegralRelativeRestriction

private theorem tau_faces_avoid_ball (m : ℕ) {r : ℝ} (hr : r < 1 / ((m : ℝ) + 1)) :
    ∀ (i : Fin (m + 2)) x, ((tauSimplex (m + 1)).face i).1 x ∈
      (closedBall (0 : Fin (m + 1) → ℝ) r)ᶜ := by
  intro i x hx
  have hnorm := tauMap_faceMap_norm m i x
  rw [tauSimplex_face_apply, mem_closedBall_zero_iff] at hx
  linarith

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
  integralModelPointSimplex m 0 (by simp; positivity)

theorem integralModelPointSimplex_translation (m : ℕ) (y : Fin (m + 1) → ℝ)
    (hy : ‖y‖ < 1 / ((m : ℝ) + 1)) :
    integralRelativeHomologyMap (m + 1) (toContinuousMap (Homeomorph.subRight y))
      (show MapsTo (Homeomorph.subRight y) ({y}ᶜ : Set _) ({0}ᶜ : Set _)
        from fun _ hx => sub_ne_zero.mpr hx) (integralModelPointSimplex m y hy) =
      integralModelSimplex m := by
  obtain ⟨r, hyr, hr⟩ := exists_between hy
  have hyr' : y ∈ closedBall (0 : Fin (m + 1) → ℝ) r :=
    mem_closedBall_zero_iff.mpr hyr.le
  let z := integralSmoothRelativeClass (I := 𝓘(ℝ, Fin (m + 1) → ℝ)) m
    (closedBall (0 : Fin (m + 1) → ℝ) r)ᶜ (tauSimplex (m + 1)) (tau_faces_avoid_ball m hr)
  have h := LinearMap.congr_fun
    (integralRelativeHomologyMap_closedBall_translation (m + 1) 0 r y hyr') z
  simp only [LinearMap.comp_apply] at h
  change integralRelativeHomologyMap (m + 1) (toContinuousMap (Homeomorph.addRight (0 - y))) _
    (integralRelativeHomologyMap (m + 1) (ContinuousMap.id _) _ z) =
    integralRelativeHomologyMap (m + 1) (ContinuousMap.id _) _ z at h
  dsimp only [z] at h
  rw [integralSmoothRelativeClass_mono, integralSmoothRelativeClass_mono] at h
  have ht : toContinuousMap (Homeomorph.addRight (0 - y)) =
      toContinuousMap (Homeomorph.subRight y) := by
    ext x
    simp [sub_eq_add_neg]
  simp only [ht] at h
  exact h

end IndexTheory.SpinCIndex.IntegralModelSimplex
