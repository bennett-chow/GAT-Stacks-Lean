/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Solution

/-! # Actual unshifted divided Bryant profiles

The continuous linear inverse transports the constructed solution and its actual
derivatives. The cleared source equation includes zero, while the derivative at
zero is computed independently of that degenerate equation.
-/
noncomputable section
open Set
open scoped ContDiff
namespace BryantProfile

/-- The actual divided-variable solution on a protected positive interval,
with its prescribed value and independently computed derivative at zero. -/
theorem exists_smooth_divided_solution (k : ℝ) :
    ∃ (d : ℝ) (_ : 0 < d) (u : ℝ → ℝ × ℝ × ℝ), Continuous u ∧
      ContDiffOn ℝ ∞ u (Ioo (-d) d) ∧ u 0 = initial k ∧
      (∀ s ∈ Icc (-d) d, 1 / 2 ≤ 1 + s * (u s).1) ∧
      (∀ s ∈ Ioo (-d) d, s • deriv u s = linearPart (u s) + s • nonlinear s (u s)) ∧
      HasDerivAt u (87 * k ^ 2 / 50, 87 * k ^ 2 / 10, 156 * k ^ 2 / 5) 0 := by
  obtain ⟨d, hd, Y, hY, hYs, hY0, hbound, _, heq, _, hder⟩ :=
    exists_smooth_solution k (by norm_num : (0 : ℝ) < 1)
  let u : ℝ → ℝ × ℝ × ℝ := fun s => initial k + coordinates.symm (Y s)
  have hsmooth : ContDiffOn ℝ ∞ u (Ioo (-d) d) :=
    contDiffOn_const.add (coordinates.symm.contDiff.comp_contDiffOn hYs)
  refine ⟨d, hd, u, continuous_const.add (coordinates.symm.continuous.comp hY),
    hsmooth, by simp [u, hY0], ?_, ?_, ?_⟩
  · intro s hs
    exact (hbound s hs).2
  · intro s hs
    have hy := (hYs.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)
    have hu := (coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      hy.hasDerivAt).const_add (initial k)
    have hu' : deriv u s = coordinates.symm (deriv Y s) := hu.deriv
    rw [hu']
    have hh := congrArg coordinates.symm (heq s hs)
    simpa only [u, forcing, map_add, map_smul, linearPart_initial,
      linearPart_coordinates_symm, ContinuousLinearEquiv.symm_apply_apply, zero_add] using hh
  · have hh := (coordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      hder).const_add (initial k)
    have hv : coordinates.symm (45 * k ^ 2 / 2, 6 * k ^ 2 / 5, -19 * k ^ 2 / 25) =
        (87 * k ^ 2 / 50, 87 * k ^ 2 / 10, 156 * k ^ 2 / 5) := by
      change (-19 * k ^ 2 / 25 + (45 * k ^ 2 / 2) / 9,
        6 * k ^ 2 / 5 + (45 * k ^ 2 / 2) / 3,
        6 * k ^ 2 / 5 + 4 * (45 * k ^ 2 / 2) / 3) = _
      ext <;> ring
    simpa only [u, ContinuousLinearEquiv.coe_coe, Function.comp_def, hv] using hh

end BryantProfile
