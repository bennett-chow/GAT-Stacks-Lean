/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.Laplacian.FiniteOrder
import RicciFlow.Analysis.Calculus.SecondOrderOperatorBounds
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator

/-!
# Actual coordinate coefficients of the evolving scalar generator

The coordinate expression is identified with the canonical Levi-Civita
Laplacian minus the actual scalar potential, for finite C2 input. Its drift
coefficient is constructed from the actual inverse metric and Christoffel symbols.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The canonical scalar diffusion generator with potential, with sign
convention A = Delta - Q. -/
def scalarGenerator (g : SmoothRiemannianMetric I M) (Q φ : M → ℝ) : M → ℝ :=
  fun x => laplacian (LeviCivita g) g φ x - Q x * φ x

/-- The actual generator sends finite C^(m+2) inputs to finite C^m outputs. -/
theorem contMDiff_scalarGenerator [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (m : ℕ) {Q φ : M → ℝ}
    (hQ : ContMDiff I 𝓘(ℝ, ℝ) m Q) (hφ : ContMDiff I 𝓘(ℝ, ℝ) (m + 2) φ) :
    ContMDiff I 𝓘(ℝ, ℝ) m (scalarGenerator g Q φ) :=
  (contMDiff_laplacian_leviCivita_of_contMDiff_add_two g m hφ).sub
    (hQ.mul (hφ.of_le (by simp)))

/-- The first-order coefficient of the canonical scalar Laplacian in an actual
preferred chart. -/
def chartLaplacianDrift (g : SmoothRiemannianMetric I M) (α : M)
    (k : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  -(∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    chartInvGramOnE g α i j y * chartChristoffel g α i j k y)

/-- The actual generator in preferred coordinates is the explicit second-order
coordinate differential operator, already for finite local C2 input. -/
theorem scalarOnE_generator_eq_coordinateSecondOrderOperator [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (Q : M → ℝ) (α : M)
    {φ : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hφ : ContMDiffOn I 𝓘(ℝ, ℝ) 2 φ U) {y : E}
    (hy : y ∈ (extChartAt I α).target) (hyU : (extChartAt I α).symm y ∈ U) :
    scalarOnE (I := I) α (fun x => laplacian (LeviCivita g) g φ x - Q x * φ x) y =
      coordinateSecondOrderOperator (chartInvGramOnE g α) (chartLaplacianDrift g α)
        (fun z => -scalarOnE (I := I) α Q z) (scalarOnE (I := I) α φ) y := by
  classical
  have hys : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    simpa only [extChartAt_source] using (extChartAt I α).map_target hy
  change laplacian (LeviCivita g) g φ ((extChartAt I α).symm y) -
    Q ((extChartAt I α).symm y) * φ ((extChartAt I α).symm y) = _
  rw [laplacian_eq_chart_hessian_trace_of_contMDiffOn_two g α hU hφ hyU hys]
  simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def,
    (extChartAt I α).right_inv hy]
  have hswap :
      (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        ∑ k : Fin (Module.finrank ℝ E), chartInvGramOnE g α i j y *
          chartChristoffel g α i j k y * partialDeriv k (scalarOnE (I := I) α φ) y) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), chartInvGramOnE g α i j y *
          chartChristoffel g α i j k y * partialDeriv k (scalarOnE (I := I) α φ) y := by
    calc
      _ = ∑ i : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), chartInvGramOnE g α i j y *
            chartChristoffel g α i j k y * partialDeriv k (scalarOnE (I := I) α φ) y := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  simp only [coordinateSecondOrderOperator, chartLaplacianDrift, mul_sub,
    Finset.mul_sum, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul, ← mul_assoc]
  change _ - (∑ i, ∑ j, ∑ k, chartInvGramOnE g α i j y *
      chartChristoffel g α i j k y * partialDeriv k (scalarOnE (I := I) α φ) y) - _ = _
  rw [hswap]
  simp only [chartInvGramOnE_def, scalarOnE_def, sub_eq_add_neg]

/-- The actual drift coefficient varies smoothly with a smooth metric family
on its original open time collar and chart target. -/
theorem contDiffOn_chartLaplacianDrift_metricFamily [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (α : M) (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => chartLaplacianDrift (g p.1) α k p.2)
      (J ×ˢ (extChartAt I α).target) := by
  have hi (i j : Fin (Module.finrank ℝ E)) :=
    chartInvGramOnE_contDiffOn_of_contMDiffOn g hg α i j
  have hΓ (i j : Fin (Module.finrank ℝ E)) :=
    chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg hJ.uniqueDiffOn α i j k
  simp only [(isOpen_extChartAt_target (I := I) α).interior_eq] at hi hΓ
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hi i j).mul (hΓ i j)).neg

end DifferentialGeometry.Geometry.Operator
