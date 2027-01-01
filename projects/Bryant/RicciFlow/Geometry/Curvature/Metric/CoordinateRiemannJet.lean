/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Metric.CoordinateScalarJet
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge

/-! # The actual Riemann four-tensor in one fixed chart

The slot convention is `Rm(X,Y,Z,W) = g(W,R(X,Y)Z)`. The chart center
stays fixed while the evaluation point varies throughout its target.
-/

noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator ChartedSpace IsManifold

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The metric two-jet formula for the covariant Riemann tensor, in standard slot order. -/
def jetRm04 {d : ℕ} (b : Fin d → E) (p : MatJet E d)
    (i j k l : Fin d) : ℝ :=
  ∑ a : Fin d, p.1 l a * jetRiemann b p k i j a

/-- All components of the covariant Riemann two-jet formula are smooth on the
invertible Gram locus. -/
theorem contDiffAt_jetRm04 {d : ℕ} (b : Fin d → E) {p : MatJet E d}
    (hp : (Matrix.of p.1).det ≠ 0) : ContDiffAt ℝ ∞ (jetRm04 b) p := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  apply contDiffAt_pi.mpr
  intro k
  apply contDiffAt_pi.mpr
  intro l
  exact ContDiffAt.sum fun a _ =>
    (contDiff_jetVal l a).contDiffAt.mul (contDiffAt_jetRiemann b hp k i j a)

variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- Components of the literal covariant Riemann tensor in the frame of one fixed chart. -/
def chartRm04Pi (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) (y : E)
    (i j k l : Fin (Module.finrank ℝ E)) : ℝ :=
  metricRm04StandardAt g ((extChartAt 𝓘(ℝ, E) α).symm y)
    (chartBasisVecFiber (I := 𝓘(ℝ, E)) α i ((extChartAt 𝓘(ℝ, E) α).symm y))
    (chartBasisVecFiber (I := 𝓘(ℝ, E)) α j ((extChartAt 𝓘(ℝ, E) α).symm y))
    (chartBasisVecFiber (I := 𝓘(ℝ, E)) α k ((extChartAt 𝓘(ℝ, E) α).symm y))
    (chartBasisVecFiber (I := 𝓘(ℝ, E)) α l ((extChartAt 𝓘(ℝ, E) α).symm y))

/-- The actual covariant Riemann tensor in the fixed chart frame equals its
metric two-jet formula at every point of the chart target, including off-center points. -/
theorem metricRm04StandardAt_chart_eq_jetRm04
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {y : E}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) α).target)
    (i j k l : Fin (Module.finrank ℝ E)) :
    metricRm04StandardAt g ((extChartAt 𝓘(ℝ, E) α).symm y)
      (chartBasisVecFiber (I := 𝓘(ℝ, E)) α i ((extChartAt 𝓘(ℝ, E) α).symm y))
      (chartBasisVecFiber (I := 𝓘(ℝ, E)) α j ((extChartAt 𝓘(ℝ, E) α).symm y))
      (chartBasisVecFiber (I := 𝓘(ℝ, E)) α k ((extChartAt 𝓘(ℝ, E) α).symm y))
      (chartBasisVecFiber (I := 𝓘(ℝ, E)) α l ((extChartAt 𝓘(ℝ, E) α).symm y)) =
      jetRm04 (chartModelBasis E) (jet2 (chartGramPi g α) y) i j k l := by
  let : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hU := (chartAt E α).open_target
  have hy' : y ∈ (chartAt E α).target := by simpa using hy
  have hs := chartGramPi_contDiffOn g α
  have hG := (hs.contDiffAt (hU.mem_nhds hy')).differentiableAt (by simp)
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
  rw [rm04_eq_inner_riem, riemannOp_chartBasisVec_alpha_eq g α k i j hx]
  simp only [map_sum, map_smul, smul_eq_mul, jetRm04]
  apply Finset.sum_congr rfl
  intro a _
  rw [(extChartAt 𝓘(ℝ, E) α).right_inv hy, chartRiemann_eq_jet g α hyi hG hG1 hG2]
  change _ * (g.inner _ _ _) = (g.inner _ _ _) * _
  ring

/-- The whole fixed-chart component array equals the formal metric two-jet map. -/
theorem chartRm04Pi_eq_jetRm04 (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (α : M) {y : E} (hy : y ∈ (chartAt E α).target) :
    chartRm04Pi g α y = jetRm04 (chartModelBasis E) (jet2 (chartGramPi g α) y) := by
  funext i j k l
  exact metricRm04StandardAt_chart_eq_jetRm04 g α (by simpa using hy) i j k l

end DifferentialGeometry.Geometry.Curvature
