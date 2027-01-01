/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Calculus.LocalExtrema
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Two line derivatives and the disk maximum principle -/

open Set Metric
open scoped ContDiff

namespace Complex

/-- One quarter of the real plane Laplacian, in the normalization
of the Levi test in a joint chart. -/
noncomputable def diskLevi (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  (deriv (deriv (fun t : ℝ => g (z + t))) 0 +
    deriv (deriv (fun t : ℝ => g (z + t * I))) 0) / 4

/-- At a local maximum it suffices to use Qin's one-variable test on
the horizontal and vertical lines through the point. -/
theorem diskLevi_nonpos {g : ℂ → ℝ} {z : ℂ} (hm : IsLocalMax g z)
    (hg : Continuous g) : diskLevi g z ≤ 0 := by
  have line (f : ℝ → ℂ) (hf : Continuous f) (hz : f 0 = z) :
      deriv (deriv (fun t => g (f t))) 0 ≤ 0 :=
    ((show IsLocalMax g (f 0) by rwa [hz]).comp_continuous hf.continuousAt).deriv_deriv_nonpos
      (hg.comp hf).continuousAt
  exact div_nonpos_of_nonpos_of_nonneg
    (add_nonpos (line (fun t => z + t) (by fun_prop) (by simp))
      (line (fun t => z + t * I) (by fun_prop) (by simp))) (by norm_num)

/-- A continuous function strictly subharmonic in the open disk
has a boundary value at least its value at the center. -/
theorem exists_circle_ge_center {g : ℂ → ℝ} (hg : Continuous g)
    (pos : ∀ z : ℂ, ‖z‖ < 1 → 0 < diskLevi g z) :
    ∃ w : Circle, g 0 ≤ g w := by
  have center : (0 : ℂ) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  obtain ⟨z, hz, high⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, center⟩ hg.continuousOn
  obtain lt | eq := (mem_closedBall_zero_iff.mp hz).lt_or_eq
  · have hm := high.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr lt))
    exact ((pos z lt).not_ge (diskLevi_nonpos hm hg)).elim
  exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr eq⟩, high center⟩

end Complex
