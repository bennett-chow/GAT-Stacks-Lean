/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialReflection

/-! # The gradient on complex lines -/

noncomputable section

open Filter Set Metric
open DifferentialGeometry.PDE.RicciFlow
open FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]


/-- Restrict to the affine complex line with the actual direction.
The disk lies inside the stated ball even for a short vector. -/
theorem spatial_line_gradient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r M : ℝ) : SpatialLineGradient E r M := by
  intro hr hm
  obtain ⟨C, hc, hd⟩ := spatial_reflection r M hr hm
  refine ⟨C, hc, ?_⟩
  intro u x hu
  have bound (v : E) (hv : ‖v‖ ≤ 1) : fderiv ℝ u x v ≤ C := by
    let A : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    let p := fun z => x + A z
    have one : A 1 = v := by simp [A]
    have zero : p 0 = x := by simp [p]
    have reg : ContDiff ℂ 2 p := contDiff_const.add A.contDiff
    have dp (z : ℂ) : fderiv ℂ p z = A :=
      ((A.hasFDerivAt (x := z)).const_add x).fderiv
    have h (z) (hz : z ∈ closedBall (0 : ℂ) r) :
        ContDiffAt ℝ 2 (u ∘ p) z ∧ |(u ∘ p) z| ≤ M ∧
          |spatialPlaneTrace (u ∘ p) z 1| ≤ M := by
      have inside : p z ∈ closedBall x r := by
        rw [mem_closedBall, dist_eq_norm, show p z - x = z • v by simp [p, A], norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans
          (by simpa [mem_closedBall] using hz)
      obtain ⟨smooth, size, tr⟩ := hu _ inside
      obtain ⟨sm, eq⟩ := native_disc_pullback p u z reg.contDiffAt smooth
      have same := eq 1
      rw [dp, one] at same
      have he : spatialPlaneTrace (u ∘ p) z 1 = spatialPlaneTrace u (p z) v := by
        unfold nativeDiscLevi at same
        unfold spatialPlaneTrace
        dsimp only at same
        linarith only [same]
      exact ⟨sm, size, he.symm ▸ tr v hv⟩
    have result := hd (u ∘ p) h
    have su : DifferentiableAt ℝ u (p 0) := by
      rw [zero]
      exact (hu x (mem_closedBall_self hr.le)).1.differentiableAt (by decide)
    have hp := reg.differentiable (by decide) 0
    rw [fderiv_comp _ su (hp.restrictScalars ℝ), hp.fderiv_restrictScalars ℝ, dp,
      ContinuousLinearMap.comp_apply, zero, ContinuousLinearMap.coe_restrictScalars', one] at result
    exact result
  intro v hv
  exact abs_le.mpr ⟨neg_le.mp (by simpa using bound (-v) (by simpa using hv)), bound v hv⟩


end MMPCheck.Projective
end
