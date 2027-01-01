/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.UniformTerminalWeights

/-! # Uniform terminal-weight limits in the actual normal maps -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {Λ E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A common terminal-pole continuity modulus gives a uniform limit under
the actual rescaled exponential map, for all weights, compact terminal
parameters and bounded frame vectors at once. -/
theorem UniformTerminalWeightFamily.rescaled_normal_uniform
    {basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E}
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {α : M}
    (N : NormalChartTube basis g J α) {a : ℝ} {C : Set (ℝ × M)}
    (hC : IsCompact C) (hCN : C ⊆ N.base) (hCa : ∀ q ∈ C, a < q.1)
    {w : Λ → (ℝ × M) → ℝ → M → ℝ} {w₀ : Λ → (ℝ × M) → ℝ}
    (h : UniformTerminalWeightFamily g a C w w₀) (R : ℝ) :
    ∀ ε > 0, ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ i, ∀ q ∈ C, ∀ v : E, ‖v‖ ≤ R →
      |w i q τ (expMap (g q.1) q.2
        (orthonormalFrameVector basis (coordinateMetricFrame g α) q (Real.sqrt τ • v))) -
          w₀ i q| < ε := by
  intro ε hε
  obtain ⟨r, hr, δ, hδ, hl⟩ := h.pole_limit ε hε
  have hlim : Tendsto (fun τ : ℝ => Real.sqrt τ * R) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using
      ((Real.continuous_sqrt.tendsto 0).mul_const R).mono_left nhdsWithin_le_nhds
  filter_upwards [eventually_admissible_compact_terminal_gaps hC hCa,
    (gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds,
    hlim.eventually_lt_const hr, hlim.eventually_lt_const N.radius_pos]
    with τ hτ hδτ hrτ hNτ i q hq v hv
  have hvnorm : ‖Real.sqrt τ • v‖ ≤ Real.sqrt τ * R := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)
  have hvN : Real.sqrt τ • v ∈ Metric.ball (0 : E) N.radius := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hvnorm.trans_lt hNτ
  apply hl i q hq τ ⟨(hτ q hq).1, le_min hδτ.le (hτ q hq).2⟩
  change riemannianEDistOf (g q.1) q.2 _ < ENNReal.ofReal r
  rw [N.radial_distance q (hCN hq) _ hvN]
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (hvnorm.trans_lt hrτ)

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
