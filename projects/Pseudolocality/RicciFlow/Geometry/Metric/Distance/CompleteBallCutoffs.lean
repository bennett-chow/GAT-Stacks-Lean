/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Distance.CompactBallCutoff
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

/-! # Complete intrinsic cutoffs and reference-metric gradient bounds -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace RicciFlow.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- One actual reference-distance cutoff works for every target metric dominated
by that reference metric, with the exact radius cost. -/
theorem exists_complete_reference_ball_cutoff
    (q : SmoothRiemannianMetric I M) (hq : RiemannianMetricComplete q)
    (o : M) {r : ℝ} (hr : 0 < r) :
    ∃ w : M → ℝ,
      (∀ x, w x ∈ Icc 0 1) ∧
      (∀ x, (riemannianEDistOf q o x).toReal ≤ r → w x = 1) ∧
      tsupport w ⊆ {x : M | riemannianEDistOf q o x ≤ ENNReal.ofReal (2 * r)} ∧
      HasCompactSupport w ∧
      (∀ α : M, LocallyLipschitzOn (extChartAt I α).target
        (w ∘ (extChartAt I α).symm)) ∧
      (∀ (g : SmoothRiemannianMetric I M) (Λ : ℝ), 0 < Λ →
        (∀ x v, q.inner x v v ≤ Λ * g.inner x v v) →
        ∀ x, g.inner x (gradientFun g w x) (gradientFun g w x) ≤ Λ * r⁻¹ ^ 2) := by
  obtain ⟨w, hw, hwi, hws, hwc, hwl, hLip, _⟩ :=
    exists_compact_ball_distance_cutoff q o hr.le (by linarith : r < 2 * r)
      (hq.closedEBall_isCompact o (2 * r))
  refine ⟨w, hw, hwi, hws, hwc, hwl, ?_⟩
  intro g Λ hΛ hg x
  let L : ℝ≥0 := ⟨r⁻¹, (inv_pos.mpr hr).le⟩
  have hL : (L : ℝ≥0∞) = ENNReal.ofReal (r⁻¹) := ENNReal.ofReal_coe_nnreal.symm
  have hLip' : ∀ x y, edist (w x) (w y) ≤ (L : ℝ≥0∞) * riemannianEDistOf q x y := by
    intro x y
    rw [hL]
    convert hLip x y using 1
    congr 2
    ring
  exact RicciFlow.Geometry.Operator.gradient_sq_le_of_reference_lipschitz q g hΛ hg hLip' x

/-- A single sequence of compact locally Lipschitz reference cutoffs tends
pointwise to one and retains uniform gradient costs for all comparable metrics. -/
theorem exists_complete_reference_cutoff_sequence
    (q : SmoothRiemannianMetric I M) (hq : RiemannianMetricComplete q) (o : M) :
    ∃ χ : ℕ → M → ℝ,
      (∀ j x, χ j x ∈ Icc 0 1) ∧
      (∀ j, HasCompactSupport (χ j)) ∧
      (∀ j α, LocallyLipschitzOn (extChartAt I α).target
        (χ j ∘ (extChartAt I α).symm)) ∧
      (∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) ∧
      (∀ (g : SmoothRiemannianMetric I M) (Λ : ℝ), 0 < Λ →
        (∀ x v, q.inner x v v ≤ Λ * g.inner x v v) →
        ∀ j x, g.inner x (gradientFun g (χ j) x) (gradientFun g (χ j) x) ≤
          Λ * ((j : ℝ) + 1)⁻¹ ^ 2) := by
  have he (j : ℕ) := exists_complete_reference_ball_cutoff q hq o
    (by positivity : 0 < (j : ℝ) + 1)
  choose χ hχ using he
  refine ⟨χ, fun j => (hχ j).1, fun j => (hχ j).2.2.2.1,
    fun j => (hχ j).2.2.2.2.1, ?_, ?_⟩
  · intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N, hN⟩ := exists_nat_gt (riemannianEDistOf q o x).toReal
    filter_upwards [eventually_ge_atTop N] with j hj
    symm
    apply (hχ j).2.1
    have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
    linarith only [hN, hNj]
  · intro g Λ hΛ hg j x
    exact (hχ j).2.2.2.2.2 g Λ hΛ hg x

end RicciFlow.Geometry.Metric
