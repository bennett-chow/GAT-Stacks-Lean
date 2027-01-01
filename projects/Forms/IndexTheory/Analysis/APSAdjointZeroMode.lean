import IndexTheory.Analysis.APSHalfLineModel

/-! # The zero-mode correction between the APS heat kernel and its adjoint -/
noncomputable section
namespace IndexTheory.SpectralEta

/-- The positive APS zero mode obeys the Dirichlet image formula. -/
theorem apsHeatKernel_zero (t u v : ℝ) :
    apsHeatKernel 0 t u v = freeHeatKernel t (u - v) - freeHeatKernel t (u + v) := by
  simp [apsHeatKernel, dirichletHeatKernel]

/-- The adjoint APS zero mode obeys the Neumann image formula. -/
theorem apsHeatKernelAdj_zero (t u v : ℝ) :
    apsHeatKernelAdj 0 t u v = freeHeatKernel t (u - v) + freeHeatKernel t (u + v) := by
  simp [apsHeatKernelAdj, robinHeatKernel]

/-- Reversing the tangential eigenvalue gives the adjoint kernel away from the zero mode. -/
theorem apsHeatKernelAdj_eq_neg_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t u v : ℝ) :
    apsHeatKernelAdj lam t u v = apsHeatKernel (-lam) t u v := by
  rcases lt_or_gt_of_ne hlam with hl | hl
  · simp [apsHeatKernelAdj, apsHeatKernel, not_le.mpr hl, neg_nonneg.mpr hl.le,
      dirichletHeatKernel]
  · simp [apsHeatKernelAdj, apsHeatKernel, hl.le, not_le.mpr (neg_neg_of_pos hl),
      robinHeatKernel]

/-- The exact missing image term at zero explains why orientation reversal alone cannot
 replace the adjoint APS heat kernel. -/
theorem apsHeatKernelAdj_eq_neg_add_zeroMode (lam t u v : ℝ) :
    apsHeatKernelAdj lam t u v = apsHeatKernel (-lam) t u v +
      if lam = 0 then 2 * freeHeatKernel t (u + v) else 0 := by
  by_cases hl : lam = 0
  · subst lam
    rw [apsHeatKernelAdj_zero, neg_zero, apsHeatKernel_zero, ite_eq_left rfl]
    ring
  · rw [apsHeatKernelAdj_eq_neg_of_ne_zero hl, ite_eq_right hl, add_zero]

end IndexTheory.SpectralEta
