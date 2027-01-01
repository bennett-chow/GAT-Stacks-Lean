/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.StrongMollification

/-! # Signed compact-support mollification and convergence of actual energy -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- One smooth sequence for a signed compactly supported locally Lipschitz
function preserves common compact support and a common Lipschitz constant,
converges uniformly, and has actual differentials converging almost everywhere. -/
theorem exists_smooth_compactSupport_uniform_derivative_approx
    {u : E → ℝ} (hu : LocallyLipschitz u) (huc : HasCompactSupport u)
    {Ω : Set E} (hΩ : IsOpen Ω) (hsupport : tsupport u ⊆ Ω) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧ tsupport u ⊆ K ∧
      ∃ C : ℝ≥0, LipschitzWith C u ∧ ∃ v : ℕ → E → ℝ,
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ tsupport (v j) ⊆ K ∧ LipschitzWith C (v j)) ∧
        TendstoUniformly v u atTop ∧
        (∀ᵐ x ∂volume, Tendsto (fun j => fderiv ℝ (v j) x) atTop (𝓝 (fderiv ℝ u x))) := by
  obtain ⟨C, hC⟩ := Euclidean.exists_lipschitzWith_of_locallyLipschitz_hasCompactSupport hu huc
  obtain ⟨δ, hδ, K, hK, hKΩ, huK, hmollK⟩ :=
    exists_isCompact_tsupport_mollifyEps_subset huc hΩ hsupport
  let ε (j : ℕ) : ℝ := δ / ((j : ℝ) + 1)
  have hε (j : ℕ) : 0 < ε j := by dsimp [ε]; positivity
  have hεδ (j : ℕ) : ε j ≤ δ :=
    div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  refine ⟨K, hK, hKΩ, huK, C, hC, fun j => mollifyEps (hε j) u, ?_,
    tendstoUniformly_mollifyEps_of_lipschitzWith hε hεlim hC,
    ae_tendsto_fderiv_mollifyEps_of_lipschitzWith hε hεlim hC⟩
  intro j
  exact ⟨mollifyEps_contDiff (hε j) hu.continuous.locallyIntegrable,
    hmollK (ε j) (hε j) (hεδ j), lipschitzWith_mollifyEps (hε j) hC⟩

/-- Common compact support and a common Lipschitz bound pass almost-everywhere
convergence of the actual differentials to convergence of the Dirichlet energies. -/
theorem tendsto_integral_sq_norm_fderiv_of_common_lipschitz_support
    {v : ℕ → E → ℝ} {u : E → ℝ} {K : Set E} {C : ℝ≥0}
    (hK : IsCompact K) (hvs : ∀ j, tsupport (v j) ⊆ K)
    (hv : ∀ j, LipschitzWith C (v j))
    (hl : ∀ᵐ x ∂volume, Tendsto (fun j => fderiv ℝ (v j) x) atTop (𝓝 (fderiv ℝ u x))) :
    Tendsto (fun j => ∫ x, ‖fderiv ℝ (v j) x‖ ^ 2) atTop
      (𝓝 (∫ x, ‖fderiv ℝ u x‖ ^ 2)) := by
  have hi : Integrable (K.indicator (fun _ : E => (C : ℝ) ^ 2)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  apply tendsto_integral_of_dominated_convergence _
    (fun j => ((measurable_fderiv ℝ (v j)).norm.pow_const 2).aestronglyMeasurable) hi
  · intro j
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ (hv j)) 2
    · rw [indicator_of_notMem hx,
        fderiv_of_notMem_tsupport ℝ (fun h => hx (hvs j h))]
      simp
  · filter_upwards [hl] with x hx
    exact hx.norm.pow 2

end RicciFlow.Analysis.Sobolev
