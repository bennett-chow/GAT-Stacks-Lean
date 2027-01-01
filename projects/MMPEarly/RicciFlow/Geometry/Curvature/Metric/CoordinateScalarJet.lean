/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
import DifferentialGeometry.Geometry.Curvature.Coordinates.ScalarTrace

/-! # The shared coordinate two-jet formula for literal scalar curvature -/

noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator ChartedSpace IsManifold

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scalar contraction of the formal Ricci two-jet. -/
def jetScalar {d : ℕ} (b : Fin d → E) (p : MatJet E d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (Matrix.of p.1)⁻¹ i j * jetRicci b p i j

/-- The scalar two-jet formula is smooth wherever its value Gram matrix is invertible. -/
theorem contDiffAt_jetScalar {d : ℕ} (b : Fin d → E) {p : MatJet E d}
    (hp : (Matrix.of p.1).det ≠ 0) : ContDiffAt ℝ ∞ (jetScalar b) p :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (contDiffAt_jetInvGram hp i j).mul (contDiffAt_jetRicci b hp i j)

variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

omit [T2Space M] in
/-- An actual smooth metric has a smooth coordinate Gram matrix on the chart target. -/
theorem chartGramPi_contDiffOn (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) :
    ContDiffOn ℝ ∞ (chartGramPi g α) (chartAt E α).target := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  change ContDiffOn ℝ ∞ (chartGramOnE g α i j) (chartAt E α).target
  simpa using chartGramOnE_contDiffOn g α i j

/-- The literal intrinsic scalar curvature equals the formal metric two-jet contraction. -/
theorem metricScalarAt_chart_eq_jetScalar (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) α).target) :
    metricScalarAt g ((extChartAt 𝓘(ℝ, E) α).symm y) =
      jetScalar (chartModelBasis E) (jet2 (chartGramPi g α) y) := by
  let : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hU : IsOpen (chartAt E α).target := (chartAt E α).open_target
  have hy' : y ∈ (chartAt E α).target := by simpa using hy
  have hs := chartGramPi_contDiffOn g α
  have hG : DifferentiableAt ℝ (chartGramPi g α) y :=
    (hs.contDiffAt (hU.mem_nhds hy')).differentiableAt (by simp)
  have hG1 : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ (chartGramPi g α) w := by
    filter_upwards [hU.mem_nhds hy'] with w hw
    exact (hs.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
  have hG2 : DifferentiableAt ℝ (fderiv ℝ (chartGramPi g α)) y :=
    (((hs.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt
      (hU.mem_nhds hy')).differentiableAt (by simp))
  have hx : (extChartAt 𝓘(ℝ, E) α).symm y ∈
      chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt 𝓘(ℝ, E) α).map_target hy
  have hyi : y ∈ interior (extChartAt 𝓘(ℝ, E) α).target := by
    rwa [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).interior_eq]
  rw [DifferentialGeometry.PDE.RicciFlow.metricScalar_chartTrace_eq g α hx]
  simp only [(extChartAt 𝓘(ℝ, E) α).right_inv hy, jetScalar]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ricciTensor_chartBasisVec_alpha_eq g α i j hx,
    (extChartAt 𝓘(ℝ, E) α).right_inv hy, chartRicci_eq_jet g α hyi hG hG1 hG2,
    jet2_chartGram_invGram]

end DifferentialGeometry.Geometry.Curvature
