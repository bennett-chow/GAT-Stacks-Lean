/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.FCapacityPotentialEstimates
import RicciFlow.Geometry.Flow.RicciFlow.NativeAngularBoundary

/-! # Strict trace and the disk maximum principle -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Boundary differences of functions with positive real Laplacian
in the open unit disk. No boundary differentiability is required. -/
def nativeStrictDiskData : Set C(↥(Metric.sphere (0 : ℂ) 1), ℝ) :=
  {f | ∃ u : ℂ → ℝ, ContinuousOn u (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ContDiffAt ℝ 2 u z ∧
      0 < fderiv ℝ (fderiv ℝ u) z 1 1 +
        fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I) ∧
    ∀ z, f z = u z.val - u 0}

/-- This family is convex and every member is nonnegative somewhere. -/
def nativeStrictDiskContract : Prop :=
  Convex ℝ nativeStrictDiskData ∧ (∀ f ∈ nativeStrictDiskData, ∃ z, 0 ≤ f z)

open Metric FCapacityCanonicalApproximation

private theorem disk_derivative_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : ℂ → F} {z : ℂ} (a b : ℝ) (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ (a • u + b • v) z = a • fderiv ℝ u z + b • fderiv ℝ v z := by
  rw [fderiv_add (hu.const_smul a) (hv.const_smul b),
    fderiv_const_smul hu, fderiv_const_smul hv]

private theorem disk_hessian_sum {u v : ℂ → ℝ} {z : ℂ} (a b : ℝ)
    (hu : ContDiffAt ℝ 2 u z) (hv : ContDiffAt ℝ 2 v z) :
    fderiv ℝ (fderiv ℝ (a • u + b • v)) z =
      a • fderiv ℝ (fderiv ℝ u) z + b • fderiv ℝ (fderiv ℝ v) z := by
  have he : fderiv ℝ (a • u + b • v) =ᶠ[𝓝 z] a • fderiv ℝ u + b • fderiv ℝ v := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with w hw hw'
    exact disk_derivative_sum a b (hw.differentiableAt (by norm_num))
      (hw'.differentiableAt (by norm_num))
  rw [he.fderiv_eq]
  exact disk_derivative_sum a b
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private theorem disk_trace_pos {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < a * x + b * y := by
  rcases ha.eq_or_lt with h | h
  · subst a
    rw [zero_add] at hs
    simpa [hs] using hy
  exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

/-- The maximum lies on the boundary since both real second
derivatives are nonpositive at an interior maximum. -/
theorem native_strict_disk : nativeStrictDiskContract := by
  constructor
  · rintro f ⟨u, hu, hu', hfu⟩ g ⟨v, hv, hv', hgv⟩ a b ha hb hs
    refine ⟨a • u + b • v, (hu.const_smul a).add (hv.const_smul b), ?_, ?_⟩
    · intro z hz
      obtain ⟨du, pu⟩ := hu' z hz
      obtain ⟨dv, pv⟩ := hv' z hz
      refine ⟨(du.const_smul a).add (dv.const_smul b), ?_⟩
      rw [disk_hessian_sum a b du dv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      linarith only [disk_trace_pos ha hb hs pu pv]
    · intro z
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, hfu, hgv,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · rintro f ⟨u, hu, hu', hf⟩
    have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
    obtain ⟨x, hx, hm⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨0, h0⟩ hu
    have he : x ∈ sphere (0 : ℂ) 1 := by
      apply mem_sphere.mpr
      apply (mem_closedBall.mp hx).eq_or_lt.resolve_right
      intro hi
      obtain ⟨hu₂, hp⟩ := hu' x (mem_ball.mpr hi)
      have hl := hm.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hi))
        ball_subset_closedBall)
      exact hp.not_ge (add_nonpos (fderiv_fderiv_apply_self_nonpos_of_isLocalMax hl hu₂ 1)
        (fderiv_fderiv_apply_self_nonpos_of_isLocalMax hl hu₂ Complex.I))
    refine ⟨⟨x, he⟩, ?_⟩
    rw [hf]
    exact sub_nonneg.mpr (hm h0)

end DifferentialGeometry.PDE.RicciFlow
end
