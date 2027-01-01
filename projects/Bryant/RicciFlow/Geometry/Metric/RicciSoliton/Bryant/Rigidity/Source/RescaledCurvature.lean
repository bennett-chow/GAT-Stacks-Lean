/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.CurvatureJets

/-! # The rescaled cylindrical curvature bounds

Bamler–Chow–Deng–Ma–Zhang, Proposition 3.8 and the spatial convergence following
it, give bounded curvature derivatives after rescaling by the potential. This file
records the squared-norm convention and deduces both curvature estimates consumed
in the normal chart.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow

namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The squared norm of the true `k`th covariant derivative is of order `s^(-2-k)` in
the chart of potential `s`. This convention uses positive integer powers in its denominator. -/
def ScaledCurvatureEstimates : Prop := ∀ k : ℕ, ∃ K ≥ 0, ∀ᶠ x in L∞,
  normSq0S g (C.chart x) (4 + k) (iterCov g 4 (metricRm04 g) k (C.chart x)) ≤ K / ‖x‖ ^ (2 + k)

/-- Bounded rescaled curvature derivatives supply intrinsic polynomial control. -/
theorem ScaledCurvatureEstimates.intrinsic (h : C.ScaledCurvatureEstimates) :
    C.IntrinsicCurvatureBounds := by
  intro k
  obtain ⟨K, hK, hb⟩ := h k
  apply (PolynomialSize.const (√K)).of_le
  filter_upwards [hb, tendsto_comap.eventually_ge_atTop (1 : ℝ)] with x hx hr
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hx.trans (div_le_self hK (one_le_pow₀ hr)))

/-- Contracting the zeroth-order curvature bound proves the required Ricci decay in
the genuine metric norm, on precisely the same exterior. -/
theorem ScaledCurvatureEstimates.ricci_decay (h : C.ScaledCurvatureEstimates) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) ≤ K / ‖x‖ ^ 2 := by
  obtain ⟨K, hK, hb⟩ := h 0
  let J := (Module.finrank ℝ Cart : ℝ) ^ 4
  have hJ : 0 ≤ J := by positivity
  refine ⟨J * K, mul_nonneg hJ hK, ?_⟩
  filter_upwards [hb] with x hx
  have he : metricRicci g = metricTraceCovariantFourField g (metricRm04 g) :=
    levi_civita_ricci_section_eq_riemann_trace g
  have h₁ := iterRic_normSq_le g (metricRm04 g) 0 (C.chart x)
  rw [← he] at h₁
  apply h₁.trans
  exact (mul_le_mul_of_nonneg_left hx hJ).trans_eq (mul_div_assoc J K (‖x‖ ^ 2)).symm

end BryantBlueprint.NormalEndChart
