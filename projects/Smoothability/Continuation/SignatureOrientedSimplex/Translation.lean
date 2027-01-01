import Continuation.SignatureOrientedSimplex.Restriction
import Continuation.DeterminantThom.Calibration.IntegralModelSimplex
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalBallHomology

/-! The actual coefficient-one simplex restricted at interior points and translated to zero. -/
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

theorem integralModelPointSimplex_translation (m : ℕ) (y : Fin (m + 1) → ℝ)
    (hy : ‖y‖ < 1 / ((m : ℝ) + 1)) :
    integralRelativeHomologyMap (m + 1) (ContinuousMap.ofClass (Homeomorph.subRight y))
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
  change integralRelativeHomologyMap (m + 1) (ContinuousMap.ofClass (Homeomorph.addRight (0 - y))) _
    (integralRelativeHomologyMap (m + 1) (ContinuousMap.id _) _ z) =
    integralRelativeHomologyMap (m + 1) (ContinuousMap.id _) _ z at h
  dsimp only [z] at h
  rw [integralSmoothRelativeClass_mono, integralSmoothRelativeClass_mono] at h
  have ht : ContinuousMap.ofClass (Homeomorph.addRight (0 - y)) =
      ContinuousMap.ofClass (Homeomorph.subRight y) := by
    apply ContinuousMap.ext
    intro x
    change x + (0 - y) = x - y
    abel
  simp only [ht] at h
  exact h

end IndexTheory.SpinCIndex.IntegralModelSimplex
