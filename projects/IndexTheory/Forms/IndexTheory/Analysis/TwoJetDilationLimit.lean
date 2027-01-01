import IndexTheory.Analysis.DilationLimit

/-! # Uniform convergence of the full finite two-jet under dilation -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace IndexTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Zeroth, first and second exterior decay estimates give uniform convergence
of the entire rescaled two-jet on a fixed positive-radius exterior. -/
theorem tendstoUniformlyOn_twoJet_rescale
    (f : E → F) {C τ R₀ a : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (ha : 0 < a)
    (hdecay : ∀ k : ℕ, k ≤ 2 → ∀ y : E, R₀ ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k f y‖ ≤ C * ‖y‖ ^ (-τ - (k : ℝ))) :
    TendstoUniformlyOn
      (fun R : ℝ => fun x : E =>
        (f (R • x), fderiv ℝ (fun y => f (R • y)) x,
          fderiv ℝ (fderiv ℝ (fun y => f (R • y))) x))
      (fun _ => (0,0,0)) atTop {x : E | a ≤ ‖x‖} := by
  have h0 := tendstoUniformlyOn_iteratedFDeriv_rescale f hC hτ ha 2 hdecay 0 (by omega)
  have h1 := tendstoUniformlyOn_iteratedFDeriv_rescale f hC hτ ha 2 hdecay 1 (by omega)
  have h2 := tendstoUniformlyOn_iteratedFDeriv_rescale f hC hτ ha 2 hdecay 2 (by omega)
  rw [Metric.tendstoUniformlyOn_iff] at h0 h1 h2
  refine (Metric.tendstoUniformlyOn_iff (α := F × (E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F))).mpr ?_
  intro ε hε
  filter_upwards [h0 ε hε,h1 ε hε,h2 ε hε] with R hR0 hR1 hR2
  intro x hx
  have hRx0 := hR0 x hx
  have hRx1 := hR1 x hx
  have hRx2 := hR2 x hx
  simp only [dist_zero_left,norm_iteratedFDeriv_zero] at hRx0
  simp only [dist_zero_left,norm_iteratedFDeriv_one] at hRx1
  have heq : ‖fderiv ℝ (fderiv ℝ (fun y => f (R • y))) x‖ =
      ‖iteratedFDeriv ℝ 2 (fun y => f (R • y)) x‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  simp only [dist_zero_left] at hRx2
  simp only [Prod.dist_eq,dist_zero_left]
  have hdist2 : dist (0 : E →L[ℝ] E →L[ℝ] F)
      (fderiv ℝ (fderiv ℝ (fun y => f (R • y))) x) =
      ‖fderiv ℝ (fderiv ℝ (fun y => f (R • y))) x‖ := by
    exact dist_zero_left (E := E →L[ℝ] E →L[ℝ] F) _
  exact max_lt hRx0 (max_lt hRx1 (hdist2.trans_lt (heq.trans_lt hRx2)))

end IndexTheory
