/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.QuadraticLimits
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.LevelConvergence

/-! # Fixed-background compactness of the normalized level metrics

The estimates for logarithms of squared lengths imply uniform equivalence to a
single reference metric. Qin's metric compactness with polarization then gives
smooth convergence of the whole marked family as soon as its spatial derivatives
are bounded in a fixed background.
-/

noncomputable section
open Set Filter Manifold Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "S" => sphere (0 : V) 1
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨by simp⟩
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

private theorem uniform_equivalence_of_log_bounds (G : ℝ → SmoothRiemannianMetric (𝓡 3) S)
    (Q : (q : S) → TangentSpace (𝓡 3) q → ℝ) (A : ℝ)
    (h : ∀ᶠ s : ℝ in atTop, ∀ q v, v ≠ 0 →
      |Real.log ((G s).inner q v v) - Real.log (Q q v)| ≤ A * s ^ (-(1 / 8 : ℝ)))
    (ref : SmoothRiemannianMetric (𝓡 3) S) :
    ∃ K : ℝ, ∀ᶠ s : ℝ in atTop, MetricUniformEquivalentOn univ ref (G s) K := by
  have he := (tendsto_const_nhds (x := A)).mul
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8))
  rw [mul_zero] at he
  obtain ⟨S₀, hS⟩ := eventually_atTop.mp (h.and (he.eventually_lt_const zero_lt_one))
  obtain ⟨B, hb⟩ := metricUniformEquivalentOn_of_compact ref (G S₀)
  refine ⟨B * Real.exp 2, (eventually_ge_atTop S₀).mono fun s hs => hb.trans ?_⟩
  refine ⟨Real.one_le_exp (by norm_num), fun q _ v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have h₀ := ((hS S₀ le_rfl).1 q v hv).trans ((hS S₀ le_rfl).2.le)
  have h₁ := ((hS s hs).1 q v hv).trans ((hS s hs).2.le)
  rw [abs_le] at h₀ h₁
  have hlo := Real.exp_le_exp.mpr (show -2 + Real.log ((G S₀).inner q v v) ≤
    Real.log ((G s).inner q v v) by linarith only [h₀.2,h₁.1])
  have hhi := Real.exp_le_exp.mpr (show Real.log ((G s).inner q v v) ≤
    2 + Real.log ((G S₀).inner q v v) by linarith only [h₀.1,h₁.2])
  rw [Real.exp_add, Real.exp_neg, Real.exp_log ((G S₀).pos q v hv),
    Real.exp_log ((G s).pos q v hv)] at hlo
  rw [Real.exp_add, Real.exp_log ((G S₀).pos q v hv), Real.exp_log ((G s).pos q v hv)] at hhi
  exact ⟨hlo, hhi⟩

/-- The original marking has a smooth limiting metric if, in addition to the
intrinsic curvature estimates, every derivative of the normalized induced metrics
is bounded on the link with respect to one fixed reference connection. -/
theorem exists_smooth_limit_of_level_jet_bounds (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (hf : C.CompactTailBands) (hc : C.ScaledCurvatureEstimates)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) (comap (norm : V → ℝ) atTop) (𝓝 0))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) (comap (norm : V → ℝ) atTop) (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) (comap (norm : V → ℝ) atTop) (𝓝 (1 / 3 : ℝ)))
    (ref : SmoothRiemannianMetric (𝓡 3) S)
    (hj : ∀ j : ℕ, ∃ B : ℝ, ∀ᶠ s : ℝ in atTop, ∀ q : S,
      metricCovDerivNorm j (C.normalizedLevelMetric s) ref q ≤ B) :
    ∃ L : SmoothRiemannianMetric (𝓡 3) S, ∀ k : ℕ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop,
      metricDerivNormSupOn univ k (C.normalizedLevelMetric s) L L < ε := by
  obtain ⟨Q, hQ, A, _, hbound⟩ := C.normalizedLevelMetric_quadratic_limits hs hf hc hR hlap hric
  obtain ⟨B, hb⟩ := uniform_equivalence_of_log_bounds C.normalizedLevelMetric Q A hbound ref
  let _ : Nonempty S := ⟨⟨north, by simp⟩⟩
  have hB : 0 < B := zero_lt_one.trans_le hb.exists.choose_spec.1
  obtain ⟨L, _, hL⟩ := exists_smooth_metric_limit_of_quadratic_limits C.normalizedLevelMetric ref
    ⟨B⁻¹, inv_pos.mpr hB, hb.mono fun s H q v => (H.2 q (mem_univ _) v).1⟩ hj Q
    (fun q v hv => (hQ q v hv).2)
  exact ⟨L, hL⟩

end BryantBlueprint.NormalEndChart
