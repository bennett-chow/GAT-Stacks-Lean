import IndexTheory.Analysis.APSHalfLineModel

/-!
# Smoothness of the half-line APS heat kernels

The half-line APS heat kernels are smooth in the space variable and satisfy the heat equation
`∂_t k = ∂_u² k - λ² k` pointwise.
-/
noncomputable section
open Set
open scoped ContDiff Topology

namespace IndexTheory

/-! ### Smoothness of the one-dimensional APS heat kernels in the space variable -/

namespace SpectralEta

theorem contDiff_erfc : ContDiff ℝ ∞ erfc := by
  have hd : deriv erfc = fun x => -(2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) :=
    funext fun x => (hasDerivAt_erfc x).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun x => (hasDerivAt_erfc x).differentiableAt, by fun_prop⟩

theorem contDiff_freeHeatKernel (t : ℝ) : ContDiff ℝ ∞ (freeHeatKernel t) := by
  unfold freeHeatKernel
  fun_prop

theorem contDiff_apsHeatKernel (lam t v : ℝ) :
    ContDiff ℝ ∞ (fun u => apsHeatKernel lam t u v) := by
  have hF := contDiff_freeHeatKernel t
  unfold apsHeatKernel dirichletHeatKernel robinHeatKernel
  split_ifs
  · exact contDiff_const.mul ((hF.comp (contDiff_id.sub contDiff_const)).sub
      (hF.comp (contDiff_id.add contDiff_const)))
  · exact (contDiff_const.mul ((hF.comp (contDiff_id.sub contDiff_const)).add
      (hF.comp (contDiff_id.add contDiff_const)))).sub
      ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
        (contDiff_id.add contDiff_const)))).mul (contDiff_erfc.comp
        (((contDiff_id.add contDiff_const).div_const _).add contDiff_const)))

/-- The APS mode heat equation in `deriv` form: `∂_t K = ∂_u² K − λ² K`. -/
theorem hasDerivAt_apsHeatKernel_time (lam : ℝ) {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    HasDerivAt (fun τ => apsHeatKernel lam τ u v)
      (deriv (deriv fun y => apsHeatKernel lam t y v) u - lam ^ 2 * apsHeatKernel lam t u v) t := by
  obtain ⟨K₁, hK₁, K₂, hK₂, hT⟩ := apsHeatKernel_heat lam ht u v
  have e1 : deriv (fun y => apsHeatKernel lam t y v) = K₁ := funext fun x => (hK₁ x).deriv
  rw [e1, hK₂.deriv]
  exact hT

/-- Second derivative of a reflected function: `(g ∘ neg)'' = g'' ∘ neg`. -/
theorem deriv_deriv_comp_neg (g : ℝ → ℝ) (s : ℝ) :
    deriv (deriv fun x => g (-x)) s = deriv (deriv g) (-s) := by
  have h1 : deriv (fun x => g (-x)) = fun x => -deriv g (-x) := funext fun x => deriv_comp_neg g x
  rw [h1, deriv.fun_neg, deriv_comp_neg, neg_neg]

end SpectralEta

end IndexTheory
