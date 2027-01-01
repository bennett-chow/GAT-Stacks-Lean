import IndexTheory.SpinCIndex.Applications.IntegralRelativeRestriction
import IndexTheory.SpinCIndex.Applications.IntegralLocalOrientationCalibration4

/-!
# Point-simplex calibration of the same original integral class

The original integral ball condition is equivalent to matching the SAME
oriented simplex in point-local homology at every point of each smaller ball.
The converse uses the existing original integral local-determination theorem
for compact supports, not a real-valued integration or pairing argument.
On a compact manifold this calibration determines the integral class uniquely.

This does not identify the point-simplex condition with the earlier tangent-
chart/translation normalization by a specified positive model generator, nor
prove existence or that the simplex class generates integral local homology.
Those sign/generator comparisons remain explicit O01 obligations.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralPointSimplexCalibration4
open IntegralSmoothRelativeSimplex IntegralLocalOrientationCalibration4 IntegralRelativeRestriction

section Four
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold I₄ ∞ M]

private theorem simplex_faces_avoid_point (o : ManifoldOrientation I₄ M 4)
    (ψ : OrientedBallParam 3 o) {r : ℝ} (hr : r < 1 / ((3 : ℝ) + 1))
    {x : M} (hx : x ∈ ψ.ballImage r) :
    ∀ (i : Fin 5) y, (ψ.simplex.face i).1 y ∈ ({x}ᶜ : Set M) := by
  intro i y
  change (ψ.simplex.face i).1 y ≠ x
  intro hxy
  exact ψ.simplex_face_not_mem hr i y (hxy.symm ▸ hx)

def IntegralOrientedPointSimplexCalibration4 (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) : Prop :=
  ∀ (ψ : OrientedBallParam 3 o) (r : ℝ) (_ : 0 < r)
      (hr : r < 1 / ((3 : ℝ) + 1)) (x : M) (hx : x ∈ ψ.ballImage r),
    integralAbsoluteToRelative 4 ({x}ᶜ : Set M) u =
      integralSmoothRelativeClass (I := I₄) (M := M) 3 ({x}ᶜ : Set M) ψ.simplex
        (simplex_faces_avoid_point o ψ hr hx)

theorem integralOrientedPointSimplexCalibration4_of_ball
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M)
    (hcal : IntegralOrientedBallCalibration4 o u) :
    IntegralOrientedPointSimplexCalibration4 o u := by
  intro ψ r hr0 hr x hx
  have hAB : (ψ.ballImage r)ᶜ ⊆ ({x}ᶜ : Set M) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr hx)
  have h := congrArg (integralRelativeHomologyMap 4 (ContinuousMap.id M) hAB)
    (hcal ψ r hr0 hr)
  rw [integralAbsoluteToRelative_mono_apply, integralSmoothRelativeClass_mono] at h
  exact h

variable [T2Space M]

theorem integralOrientedBallCalibration4_of_pointSimplex
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M)
    (hcal : IntegralOrientedPointSimplexCalibration4 o u) :
    IntegralOrientedBallCalibration4 o u := by
  intro ψ r hr0 hr
  have hr1 : r ≤ 1 := by norm_num at hr; linarith
  apply integralRelativeHomology_eq_of_local_restrictions
    (E := EuclideanSpace ℝ (Fin 4)) 4 (by simp) (ψ.ballImage r) (ψ.isCompact_ballImage hr1)
  intro x hx
  rw [integralAbsoluteToRelative_mono_apply, integralSmoothRelativeClass_mono]
  exact hcal ψ r hr0 hr x hx

theorem integralOrientedBallCalibration4_iff_pointSimplex
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M) :
    IntegralOrientedBallCalibration4 o u ↔ IntegralOrientedPointSimplexCalibration4 o u :=
  ⟨integralOrientedPointSimplexCalibration4_of_ball o u,
    integralOrientedBallCalibration4_of_pointSimplex o u⟩

theorem integralOrientedBallCalibration4_unique [CompactSpace M]
    (o : ManifoldOrientation I₄ M 4) (u v : integralSingularHomology 4 M)
    (hu : IntegralOrientedBallCalibration4 o u) (hv : IntegralOrientedBallCalibration4 o v) : u = v := by
  apply integralAbsolute_eq_of_local_restrictions (E := EuclideanSpace ℝ (Fin 4)) 4 (by simp)
  intro x
  obtain ⟨ψ, hψ⟩ := exists_orientedBallParam o x
  have hx : x ∈ ψ.ballImage (1 / 8) :=
    ⟨0, Metric.mem_closedBall_self (by norm_num), hψ⟩
  exact (integralOrientedPointSimplexCalibration4_of_ball o u hu ψ (1/8)
    (by norm_num) (by norm_num) x hx).trans
      (integralOrientedPointSimplexCalibration4_of_ball o v hv ψ (1/8)
        (by norm_num) (by norm_num) x hx).symm
end Four

end IndexTheory.SpinCIndex.IntegralPointSimplexCalibration4
