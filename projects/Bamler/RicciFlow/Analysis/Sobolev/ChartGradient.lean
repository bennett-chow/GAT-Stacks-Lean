/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.QuadraticForm
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus

/-!
# Compact-chart bounds for actual Riemannian gradient energy

On a compact subset of one chart, a single nonnegative constant bounds both
metric gradient energy and its actual chart-volume-density multiple by the
squared coordinate derivative norm. The bound is uniform in the scalar function.
It applies at its actual differentiability points, including differences of
smooth approximants and a locally Lipschitz limit where both are differentiable.

The proof uses the operator norm of the actual inverse-metric bilinear form.
No compactness, completeness or finite volume of the ambient manifold is assumed.
Chart transport and finite partition assembly are separate consumers.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology Matrix.Norms.Elementwise
namespace RicciFlow.Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem continuousOn_chartGradientBilin
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContinuousOn (chartGradientBilin g α) (chartAt H α).source := by
  have hA : ContinuousOn (chartInvGramMatrix g α) (chartAt H α).source := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    simpa only [trivializationAt_baseSet_eq_chartAt_source] using
      (chartInvGramMatrix_entry_contMDiffOn g α i j).continuousOn
  exact (Matrix.covectorBilin (chartModelBasis E)).continuous.comp_continuousOn hA

private theorem exists_weighted_chart_gradient_energy_bound
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (chartAt H α).source)
    (w : M → ℝ) (hw : ContinuousOn w K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℝ) (x : M), x ∈ K →
      MDifferentiableAt I 𝓘(ℝ, ℝ) f x →
      w x * g.inner x (gradientFun g f x) (gradientFun g f x) ≤
        C * ‖fderiv ℝ (scalarOnE (I := I) α f) (extChartAt I α x)‖ ^ 2 := by
  have hc : ContinuousOn (fun x => w x • chartGradientBilin g α x) K :=
    hw.smul ((continuousOn_chartGradientBilin g α).mono hKs)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro f x hx hf
  have he := grad_norm_sq_eq_chartGradientBilin g α hf (hKs hx)
  change g.inner x (gradientFun g f x) (gradientFun g f x) = _ at he
  rw [he]
  let L := fderiv ℝ (scalarOnE (I := I) α f) (extChartAt I α x)
  have hh := (w x • chartGradientBilin g α x).le_opNorm₂ L L
  calc
    w x * chartGradientBilin g α x L L ≤
        ‖(w x • chartGradientBilin g α x) L L‖ := by
      simpa only [smul_apply, smul_eq_mul, Real.norm_eq_abs] using le_abs_self
        (w x * chartGradientBilin g α x L L)
    _ ≤ ‖w x • chartGradientBilin g α x‖ * ‖L‖ * ‖L‖ := hh
    _ ≤ max B 0 * ‖L‖ ^ 2 := by
      have hb := (hB x hx).trans (le_max_left B 0)
      nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖L‖)]

/-- On a compact subset of a chart, one constant controls both the actual metric
energy and density-weighted energy by the squared coordinate derivative norm.
The same constant works for every function at each of its differentiability points. -/
theorem exists_chart_gradient_energy_bounds
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (chartAt H α).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℝ) (x : M), x ∈ K →
      MDifferentiableAt I 𝓘(ℝ, ℝ) f x →
      g.inner x (gradientFun g f x) (gradientFun g f x) ≤
        C * ‖fderiv ℝ (scalarOnE (I := I) α f) (extChartAt I α x)‖ ^ 2 ∧
      chartDensity g α x * g.inner x (gradientFun g f x) (gradientFun g f x) ≤
        C * ‖fderiv ℝ (scalarOnE (I := I) α f) (extChartAt I α x)‖ ^ 2 := by
  obtain ⟨A, hA, ha⟩ := exists_weighted_chart_gradient_energy_bound g α hK hKs
    (fun _ => 1) continuousOn_const
  have hd : ContinuousOn (chartDensity g α) K := by
    apply (chartDensity_continuousOn g α).mono
    simpa only [trivializationAt_baseSet_eq_chartAt_source] using hKs
  obtain ⟨B, _, hb⟩ := exists_weighted_chart_gradient_energy_bound g α hK hKs
    (chartDensity g α) hd
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro f x hx hf
  constructor
  · have h := ha f x hx hf
    simp only [one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left A B) (sq_nonneg _))
  · exact (hb f x hx hf).trans
      (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg _))

end RicciFlow.Analysis.Sobolev
