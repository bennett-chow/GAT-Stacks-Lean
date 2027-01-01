import IndexTheory.Analysis.DilationDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Uniform convergence of rescaled exterior jets -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace IndexTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Exterior finite-order decay gives uniform convergence of every retained
rescaled derivative on the fixed exterior of any positive-radius ball. -/
theorem tendstoUniformlyOn_iteratedFDeriv_rescale
    (f : E → F) {C τ R₀ a : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ)
    (ha : 0 < a) (N : ℕ)
    (hdecay : ∀ k : ℕ, k ≤ N → ∀ y : E, R₀ ≤ ‖y‖ →
      ‖iteratedFDeriv ℝ k f y‖ ≤ C * ‖y‖ ^ (-τ - (k : ℝ)))
    (k : ℕ) (hk : k ≤ N) :
    TendstoUniformlyOn
      (fun R : ℝ => fun x : E => iteratedFDeriv ℝ k (fun y => f (R • y)) x)
      (fun _ => 0) atTop {x : E | a ≤ ‖x‖} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun R : ℝ => (C * a ^ (-τ - (k : ℝ))) * R ^ (-τ))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hτ).const_mul (C * a ^ (-τ - (k : ℝ)))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (R₀ / a),
    hlim.eventually (gt_mem_nhds hε)] with R hR hRa hsmall
  intro x hx
  have hthreshold : R₀ ≤ R * a := (div_le_iff₀ ha).mp hRa
  have hb := norm_iteratedFDeriv_rescale_le f hC hτ.le ha hR hthreshold k
    (hdecay k hk) hx
  simpa only [dist_zero_left] using hb.trans_lt hsmall

end IndexTheory
