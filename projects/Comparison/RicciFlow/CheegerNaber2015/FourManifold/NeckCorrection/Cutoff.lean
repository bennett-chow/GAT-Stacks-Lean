/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Invariant cutoff on a buffered Euclidean annulus, with a single derivative bound. -/
noncomputable section
open Set Function Metric
open scoped ContDiff
namespace DifferentialGeometry.FourManifold
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- A radial cutoff equal to one on the middle band, with support in the larger closed
annulus. Its derivative bound is chosen before the neck chart and its deck group. -/
theorem exists_radial_neck_cutoff {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) : ∃ (w : E → ℝ) (C : ℝ), 0 ≤ C ∧ ContDiff ℝ ∞ w ∧
      (∀ x, w x ∈ Icc 0 1) ∧ (∀ (A : E ≃ₗᵢ[ℝ] E) x, w (A x) = w x) ∧
      (∀ x, ‖x‖ ∈ Icc b c → w x = 1) ∧ (∀ x ∈ tsupport w, ‖x‖ ∈ Icc a d) ∧
      ∀ x ∈ tsupport w, ‖fderiv ℝ w x‖ ≤ C := by
  have hb := ha.trans_lt hab
  have hc := hb.trans_le hbc
  have hd := hc.trans hcd
  have hu : Icc (b^2) (c^2) ⊆ Ioo (a^2) (d^2) := fun x hx =>
    ⟨(sq_lt_sq' (by linarith) hab).trans_le hx.1,hx.2.trans_lt (sq_lt_sq' (by linarith) hcd)⟩
  obtain ⟨f,hf,h01,hs,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_Ioo isClosed_Icc hu
  let w (x : E) := f (‖x‖^2)
  have hw : ContDiff ℝ ∞ w := hf.comp (contDiff_norm_sq ℝ)
  have hclosed : IsClosed {x : E | ‖x‖ ∈ Icc a d} := isClosed_Icc.preimage continuous_norm
  have hsupport : tsupport w ⊆ {x : E | ‖x‖ ∈ Icc a d} := by
    apply closure_minimal _ hclosed
    intro x hx
    have h : ‖x‖^2 ∈ support f := hx
    rw [hs] at h
    exact ⟨(sq_lt_sq₀ ha (norm_nonneg x)).mp h.1 |>.le,
      ((sq_lt_sq₀ (norm_nonneg x) hd.le).mp h.2).le⟩
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) d).exists_bound_of_continuousOn
    (hw.continuous_fderiv (by simp)).continuousOn
  refine ⟨w,max C 0,le_max_right ..,hw,fun x => h01 ⟨_,rfl⟩,?_,?_,hsupport,?_⟩
  · intro A x
    simp only [w,A.norm_map]
  · intro x hx
    exact (h1 _).mp ⟨(sq_le_sq₀ hb.le (norm_nonneg _)).mpr hx.1,
      (sq_le_sq₀ (norm_nonneg _) hc.le).mpr hx.2⟩
  · intro x hx
    exact (hC x (by simpa only [mem_closedBall,dist_zero_right] using (hsupport hx).2)).trans
      (le_max_left ..)

end DifferentialGeometry.FourManifold
