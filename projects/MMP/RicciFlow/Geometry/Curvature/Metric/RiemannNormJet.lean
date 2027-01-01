/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Metric.CoordinateRiemannJet
import RicciFlow.Geometry.Metric.TensorInner.CoordinateNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm

/-! # The Riemannian curvature norm as a metric two-jet function

This is the Hilbert--Schmidt norm using the candidate metric itself in every
contraction. Continuity includes flat reference metrics, where the square root
need not be differentiable.
-/

noncomputable section
open Set Filter
open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open ChartedSpace IsManifold

namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Squared Riemannian norm of the formal covariant Riemann tensor, contracting
all four slots with the inverse value Gram matrix. -/
def jetRmNormSq {d : ℕ} (b : Fin d → E) (p : MatJet E d) : ℝ :=
  ∑ s : Fin 4 → Fin d, ∑ t : Fin 4 → Fin d,
    (∏ j : Fin 4, (Matrix.of p.1)⁻¹ (s j) (t j)) *
      jetRm04 b p (s 0) (s 1) (s 2) (s 3) *
      jetRm04 b p (t 0) (t 1) (t 2) (t 3)

/-- The squared curvature norm formula is smooth on the invertible Gram locus. -/
theorem contDiffAt_jetRmNormSq {d : ℕ} (b : Fin d → E) {p : MatJet E d}
    (hp : (Matrix.of p.1).det ≠ 0) : ContDiffAt ℝ ∞ (jetRmNormSq b) p := by
  have hR (i j k l : Fin d) :
      ContDiffAt ℝ ∞ (fun q => jetRm04 b q i j k l) p :=
    contDiffAt_pi.mp (contDiffAt_pi.mp (contDiffAt_pi.mp
      (contDiffAt_pi.mp (contDiffAt_jetRm04 b hp) i) j) k) l
  exact ContDiffAt.sum fun s _ => ContDiffAt.sum fun t _ =>
    ((contDiffAt_prod fun j _ => contDiffAt_jetInvGram hp (s j) (t j)).mul
      (hR (s 0) (s 1) (s 2) (s 3))).mul (hR (t 0) (t 1) (t 2) (t 3))

/-- Taking the square root remains continuous even at zero curvature. -/
theorem continuousAt_sqrt_jetRmNormSq {d : ℕ} (b : Fin d → E) {p : MatJet E d}
    (hp : (Matrix.of p.1).det ≠ 0) :
    ContinuousAt (fun q => Real.sqrt (jetRmNormSq b q)) p :=
  Real.continuous_sqrt.continuousAt.comp (contDiffAt_jetRmNormSq b hp).continuousAt

variable [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

/-- The actual metric curvature tensor squared norm equals the fixed-chart formula. -/
theorem normSq0S_metricRm04At_eq_jetRmNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {y : E}
    (hy : y ∈ (chartAt E α).target) :
    normSq0S g ((extChartAt 𝓘(ℝ, E) α).symm y) 4
      (metricRm04At g ((extChartAt 𝓘(ℝ, E) α).symm y)) =
      jetRmNormSq (chartModelBasis E) (jet2 (chartGramPi g α) y) := by
  have hx : (extChartAt 𝓘(ℝ, E) α).symm y ∈ (chartAt E α).source := by
    simpa using (chartAt E α).map_target hy
  rw [normSq0S_eq_chart_components g α _ hx]
  have hcomp (s : Fin 4 → Fin (Module.finrank ℝ E)) :
      metricRm04At g ((extChartAt 𝓘(ℝ, E) α).symm y)
        (fun j => chartBasisVecFiber (I := 𝓘(ℝ, E)) α (s j)
          ((extChartAt 𝓘(ℝ, E) α).symm y)) =
      jetRm04 (chartModelBasis E) (jet2 (chartGramPi g α) y) (s 0) (s 1) (s 2) (s 3) := by
    rw [← metricRm04StandardAt_chart_eq_jetRm04 g α (by simpa using hy)]
    unfold metricRm04StandardAt tensor04StandardAt
    congr 1
    funext j
    fin_cases j <;> simp [vec4]
  simp only [hcomp, jetRmNormSq]
  rfl

/-- The actual curvature norm, measured in its own metric, equals the square root
of the formal two-jet contraction throughout one fixed chart. -/
theorem curvDerivNorm_zero_chart_eq_sqrt_jetRmNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) {y : E}
    (hy : y ∈ (chartAt E α).target) :
    CheegerGromovCompactness.curvDerivNorm 0 g ((extChartAt 𝓘(ℝ, E) α).symm y) =
      Real.sqrt (jetRmNormSq (chartModelBasis E) (jet2 (chartGramPi g α) y)) := by
  change Real.sqrt (normSq0S g _ 4 (metricRm04At g _)) = _
  rw [normSq0S_metricRm04At_eq_jetRmNormSq g α hy]

end DifferentialGeometry.Geometry.Curvature
