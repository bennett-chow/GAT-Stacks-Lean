import IndexTheory.Analysis.APSHalfLineModel

/-!
# Gaussian bounds for the half-line APS heat kernels

For `u, v ≥ 0`, the Dirichlet, Robin and APS half-line heat kernels of each eigenvalue `λ` satisfy
`|k_λ(t, u, v)| ≤ (2/√(4πt) + 2|λ|) e^{-λ² t} e^{-(u - v)²/4t}`.
-/
noncomputable section
open Set Filter Topology

namespace IndexTheory

/-! ### Off-diagonal Gaussian bounds for the one-dimensional APS heat kernels

For `u, v ≥ 0` and `t > 0`, each one-mode APS kernel (`D*D` and `DD*`) satisfies
`|k_λ(t, u, v)| ≤ (2/√(4πt) + 2|λ|) e^{-λ²t} e^{-(u-v)²/4t}`. -/

namespace SpectralEta

private theorem c2_free_le {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    freeHeatKernel t (u + v) ≤ freeHeatKernel t (u - v) := by
  unfold freeHeatKernel
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [Real.exp_le_exp]
  rw [div_le_div_iff_of_pos_right (by linarith)]
  nlinarith [mul_nonneg hu hv]

private theorem c2_free_nonneg (t x : ℝ) : 0 ≤ freeHeatKernel t x := by
  unfold freeHeatKernel; positivity

private theorem c2_free_le_gauss (t x : ℝ) :
    freeHeatKernel t x = (1 / Real.sqrt (4 * Real.pi * t)) * Real.exp (-x ^ 2 / (4 * t)) := by
  unfold freeHeatKernel; ring

theorem abs_dirichletHeatKernel_le (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |dirichletHeatKernel lam t u v| ≤
      2 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(u - v) ^ 2 / (4 * t)) := by
  unfold dirichletHeatKernel
  have h1 := c2_free_le ht hu hv
  have h2 := c2_free_nonneg t (u + v)
  have h3 := c2_free_nonneg t (u - v)
  rw [abs_mul, Real.abs_exp]
  have hd : |freeHeatKernel t (u - v) - freeHeatKernel t (u + v)| ≤ 2 * freeHeatKernel t (u - v) := by
    rw [abs_le]; constructor <;> linarith
  calc Real.exp (-(lam ^ 2) * t) * |freeHeatKernel t (u - v) - freeHeatKernel t (u + v)|
      ≤ Real.exp (-(lam ^ 2) * t) * (2 * freeHeatKernel t (u - v)) :=
        mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
    _ = _ := by rw [c2_free_le_gauss]; ring

private theorem c2_robin_correction_le (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |lam| * Real.exp (|lam| * (u + v)) * erfc ((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t) ≤
      2 * |lam| * Real.exp (-(lam ^ 2) * t) * Real.exp (-(u + v) ^ 2 / (4 * t)) := by
  have hq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have harg : 0 ≤ (u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t := by positivity
  have he := erfc_le _ harg
  have hexp : Real.exp (|lam| * (u + v)) *
      Real.exp (-((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t) ^ 2) =
      Real.exp (-(lam ^ 2) * t) * Real.exp (-(u + v) ^ 2 / (4 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hl : |lam| ^ 2 = lam ^ 2 := sq_abs lam
    field_simp
    rw [hsq]
    linear_combination (-16 * t ^ 3) * hl
  calc |lam| * Real.exp (|lam| * (u + v)) * erfc ((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t)
      ≤ |lam| * Real.exp (|lam| * (u + v)) *
          (2 * Real.exp (-((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t) ^ 2)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = 2 * |lam| * (Real.exp (|lam| * (u + v)) *
          Real.exp (-((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t) ^ 2)) := by ring
    _ = _ := by rw [hexp]; ring

private theorem c2_gauss_le {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.exp (-(u + v) ^ 2 / (4 * t)) ≤ Real.exp (-(u - v) ^ 2 / (4 * t)) := by
  rw [Real.exp_le_exp, div_le_div_iff_of_pos_right (by linarith)]
  nlinarith [mul_nonneg hu hv]

/-- **Off-diagonal Gaussian bound for the Robin kernel.** -/
theorem abs_robinHeatKernel_le (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |robinHeatKernel lam t u v| ≤
      (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(u - v) ^ 2 / (4 * t)) := by
  unfold robinHeatKernel
  have h1 := c2_free_le ht hu hv
  have h2 := c2_free_nonneg t (u + v)
  have h3 := c2_free_nonneg t (u - v)
  have hc := c2_robin_correction_le lam ht hu hv
  have hc0 : 0 ≤ |lam| * Real.exp (|lam| * (u + v)) *
      erfc ((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t) := by
    have := erfc_nonneg ((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t)
    positivity
  have hg := c2_gauss_le ht hu hv
  have he := (Real.exp_pos (-(lam ^ 2) * t)).le
  have hA : 0 ≤ Real.exp (-(lam ^ 2) * t) * (freeHeatKernel t (u - v) + freeHeatKernel t (u + v)) :=
    mul_nonneg he (by linarith)
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg hA, abs_of_nonneg hc0]
  have hF : freeHeatKernel t (u - v) =
      1 / Real.sqrt (4 * Real.pi * t) * Real.exp (-(u - v) ^ 2 / (4 * t)) := c2_free_le_gauss t _
  have hl : 0 ≤ 2 * |lam| * Real.exp (-(lam ^ 2) * t) := by positivity
  calc Real.exp (-(lam ^ 2) * t) * (freeHeatKernel t (u - v) + freeHeatKernel t (u + v)) +
        |lam| * Real.exp (|lam| * (u + v)) *
          erfc ((u + v) / (2 * Real.sqrt t) + |lam| * Real.sqrt t)
      ≤ Real.exp (-(lam ^ 2) * t) * (2 * freeHeatKernel t (u - v)) +
          2 * |lam| * Real.exp (-(lam ^ 2) * t) * Real.exp (-(u - v) ^ 2 / (4 * t)) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) he)
          (hc.trans (mul_le_mul_of_nonneg_left hg hl))
    _ = _ := by rw [hF]; ring

/-- **Off-diagonal Gaussian bound** for the `D*D` mode kernel. -/
theorem abs_apsHeatKernel_le (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |apsHeatKernel lam t u v| ≤
      (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(u - v) ^ 2 / (4 * t)) := by
  unfold apsHeatKernel
  split_ifs
  · refine (abs_dirichletHeatKernel_le lam ht hu hv).trans ?_
    gcongr
    linarith [abs_nonneg lam]
  · exact abs_robinHeatKernel_le lam ht hu hv

/-- **Off-diagonal Gaussian bound** for the `DD*` mode kernel. -/
theorem abs_apsHeatKernelAdj_le (lam : ℝ) {t u v : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |apsHeatKernelAdj lam t u v| ≤
      (2 / Real.sqrt (4 * Real.pi * t) + 2 * |lam|) * Real.exp (-(lam ^ 2) * t) *
        Real.exp (-(u - v) ^ 2 / (4 * t)) := by
  unfold apsHeatKernelAdj
  split_ifs
  · exact abs_robinHeatKernel_le lam ht hu hv
  · refine (abs_dirichletHeatKernel_le lam ht hu hv).trans ?_
    gcongr
    linarith [abs_nonneg lam]

end SpectralEta

end IndexTheory
