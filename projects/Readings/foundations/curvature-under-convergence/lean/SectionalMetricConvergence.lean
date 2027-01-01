/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.TensorConvergence
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz

/-! # Sectional curvature under convergence through two spatial derivatives -/

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness
open Set Filter DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- With the base point and spanning vectors fixed, convergence of the metric
through order two gives convergence of the sectional curvature of their plane.
The Gram determinant in the denominator is strictly positive at the limit. -/
theorem MetricCPConvergenceOn.tendsto_sectionalCurvature [I.Boundaryless]
    {G : ℕ → SmoothRiemannianMetric I M} {g ref : SmoothRiemannianMetric I M}
    {K : Set M} (h : MetricCPConvergenceOn K 2 G g ref) (hK : IsCompact K)
    {x : M} (hx : x ∈ K) (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    Tendsto (fun k => sectionalCurvature (G k) x v w) atTop
      (𝓝 (sectionalCurvature g x v w)) := by
  have hrm := h.tendsto_metricRm04StandardAt hK hx v w w v
  have hden := ((h.tendsto_inner hK hx v v).mul (h.tendsto_inner hK hx w w)).sub
    ((h.tendsto_inner hK hx v w).pow 2)
  have hp := sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hvw
  rw [sectionalCurvature_eq_metricRm04StandardAt_div g x v w]
  apply (hrm.div hden hp.ne').congr
  intro k
  exact (sectionalCurvature_eq_metricRm04StandardAt_div (G k) x v w).symm
-- End of MetricCPConvergenceOn.tendsto_sectionalCurvature

/-- Uniform bounds at each derivative order with a positive rate give the
usual fixed-gauge smooth convergence on every compact set along integer times. -/
theorem metricCInfConvergenceOn_of_exponential
    (G : ℝ → SmoothRiemannianMetric I M) (g ref : SmoothRiemannianMetric I M)
    {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    (h : ∀ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≥ 0, ∀ x : M,
      metricDerivNorm j (G t) g ref x ≤ A * Real.exp (-γ j * t)) (K : Set M) :
    MetricCInfConvergenceOn K (fun k : ℕ => G k) g ref := by
  intro p ε hε
  have he (j : ℕ) : ∀ᶠ k : ℕ in atTop, ∀ x : M,
      metricDerivNorm j (G k) g ref x ≤ ε / 2 := by
    obtain ⟨A, _, hA⟩ := h j
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (hγ j))
    have hz : Tendsto (fun k : ℕ => A * Real.exp (-γ j * k)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul, mul_zero] using
        (tendsto_const_nhds (x := A)).mul ht
    filter_upwards [hz.eventually (Iio_mem_nhds (half_pos hε))] with k hk x
    exact (hA k k.cast_nonneg x).trans (le_of_lt hk)
  have hall := (Finset.eventually_all (I := Finset.range (p + 1)) (l := atTop)
    (p := fun j (k : ℕ) => ∀ x : M, metricDerivNorm j (G k) g ref x ≤ ε / 2)).2
    (fun j _ => he j)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hall
  refine ⟨k₀, fun k hk => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  exact metricDerivNormSupOn_le_of_forall K p (G k) g ref _ (half_pos hε).le
    (fun j hj x _ => hk₀ k hk j (Finset.mem_range.mpr (by omega)) x)
-- End of metricCInfConvergenceOn_of_exponential

end DifferentialGeometry.CheegerGromovCompactness
