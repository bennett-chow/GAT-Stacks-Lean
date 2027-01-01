import IndexTheory.Analysis.APSHalfLineDerivativeBounds

/-!
# Intertwining of the half-line APS heat kernels

The half-line APS heat kernels are symmetric, and `(∂_u + λ) k = (-∂_v + λ) k^adj`, which is the
one-dimensional form of the signature operator intertwining the two heat problems.
-/
noncomputable section
open Set
open scoped Topology

namespace IndexTheory

namespace SpectralEta

/-- The Gaussian part of the `u`-derivative of the Robin tail:
`a e^{aw} (−(2/√π) e^{−z²}) (1/(2√t)) = −2 a e^{−a²t} G_t(w)`, `z = w/(2√t) + a√t`. -/
theorem robin_gauss_term {t : ℝ} (ht : 0 < t) (a w : ℝ) :
    a * Real.exp (a * w) * (-(2 / Real.sqrt Real.pi) *
        Real.exp (-(w / (2 * Real.sqrt t) + a * Real.sqrt t) ^ 2) * (1 / (2 * Real.sqrt t))) =
      -2 * a * Real.exp (-(a ^ 2) * t) * freeHeatKernel t w := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set r := Real.sqrt t with hr
  have htr : t = r ^ 2 := (Real.sq_sqrt ht.le).symm
  have hsq : Real.sqrt (4 * Real.pi * t) = 2 * (Real.sqrt Real.pi * r) := by
    rw [htr, show 4 * Real.pi * r ^ 2 = (2 * r) ^ 2 * Real.pi by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
    ring
  have hz : Real.exp (-(w / (2 * r) + a * r) ^ 2) =
      Real.exp (-(a ^ 2) * t) * Real.exp (-w ^ 2 / (4 * t)) * Real.exp (-(a * w)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    rw [htr]
    field_simp
    ring
  unfold freeHeatKernel
  rw [hz, hsq, Real.exp_neg (a * w)]
  have he := Real.exp_pos (a * w)
  field_simp

theorem freeHeatKernel_neg (t x : ℝ) : freeHeatKernel t (-x) = freeHeatKernel t x := by
  simp [freeHeatKernel]

theorem freeHeatKernel_sub_comm (t u v : ℝ) : freeHeatKernel t (v - u) = freeHeatKernel t (u - v) := by
  rw [← freeHeatKernel_neg, neg_sub]

/-- The APS mode heat kernel is symmetric: `k_λ(t, u, v) = k_λ(t, v, u)` (`D*D` with the APS
condition is self-adjoint on one mode). -/
theorem apsHeatKernel_symm (lam t u v : ℝ) : apsHeatKernel lam t u v = apsHeatKernel lam t v u := by
  simp only [apsHeatKernel, dirichletHeatKernel, robinHeatKernel, freeHeatKernel_sub_comm t u v,
    add_comm u v]

/-- The adjoint APS mode heat kernel is symmetric too. -/
theorem apsHeatKernelAdj_symm (lam t u v : ℝ) :
    apsHeatKernelAdj lam t u v = apsHeatKernelAdj lam t v u := by
  simp only [apsHeatKernelAdj, dirichletHeatKernel, robinHeatKernel, freeHeatKernel_sub_comm t u v,
    add_comm u v]

/-- **One-mode intertwining (I1)**: `D e^{-tD*D} = e^{-tDD*} D` for `D = ∂_u + λ` on the half
line, in kernel form `(∂_u + λ)_u k_λ(t, u, v) = (−∂_v + λ)_v k^adj_λ(t, u, v)`; the `v`-derivative
of the symmetric adjoint kernel is `∂_1 k^adj_λ(t, v, u)`. -/
theorem apsHeatKernel_intertwine (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    apsHeatKernelDu lam t u v + lam * apsHeatKernel lam t u v =
      -apsHeatKernelAdjDu lam t v u + lam * apsHeatKernelAdj lam t u v := by
  rcases le_or_gt 0 lam with hl | hl
  · have ha : |lam| = lam := abs_of_nonneg hl
    simp only [apsHeatKernelDu, apsHeatKernel, apsHeatKernelAdjDu, apsHeatKernelAdj, hl,
      ↓reduceIte, dirichletHeatKernelDu, dirichletHeatKernel, robinHeatKernelDu, robinHeatKernel]
    rw [robin_gauss_term ht, freeHeatKernel_sub_comm t u v, add_comm v u, ha]
    ring
  · have ha : |lam| = -lam := abs_of_neg hl
    have hn : ¬ 0 ≤ lam := not_le.mpr hl
    simp only [apsHeatKernelDu, apsHeatKernel, apsHeatKernelAdjDu, apsHeatKernelAdj, hn,
      ↓reduceIte, dirichletHeatKernelDu, dirichletHeatKernel, robinHeatKernelDu, robinHeatKernel]
    rw [robin_gauss_term ht, sq_abs, freeHeatKernel_sub_comm t v u, add_comm v u, ha]
    ring

end SpectralEta

end IndexTheory
