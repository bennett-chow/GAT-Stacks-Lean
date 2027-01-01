/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Manifold
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CurvatureFromJet

/-! # Curvature is linear in second metric derivatives and quadratic in first derivatives -/

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
namespace DifferentialGeometry
open Geometry.Curvature Tensor.Coordinates Geometry.Operator Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartInvGramOnE_metricInverseInBasis (g : SmoothRiemannianMetric I M) (x : M) :
    MetricInverseInBasis g x (centeredChartTangentBasis (I := I) x)
      (fun i j => chartInvGramOnE g x i j (extChartAt I x x)) := by
  have hbas (i : Fin (Module.finrank ℝ E)) :
      chartBasisVecFiber (I := I) x i x = centeredChartTangentBasis (I := I) x i := by
    exact (congrFun ((trivializationAt E (TangentSpace I) x).symm_continuousLinearEquivAt_eq
      (FiberBundle.mem_baseSet_trivializationAt' x)) (chartModelBasis E i)).symm
  have hG (i j : Fin (Module.finrank ℝ E)) :
      g.inner x (centeredChartTangentBasis (I := I) x i) (centeredChartTangentBasis (I := I) x j) =
      chartGramMatrix g x x i j := by rw [chartGramMatrix_apply, hbas, hbas]
  intro i j
  simp only [chartInvGramOnE_def, (extChartAt I x).left_inv (mem_extChartAt_source x), hG]
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x
  constructor <;> rw [← Matrix.mul_apply]
  · rw [chartInvGramMatrix_mul_chartGramMatrix g x hb, Matrix.one_apply]
  · rw [chartGramMatrix_mul_chartInvGramMatrix g x hb, Matrix.one_apply]

/-- The Riemann tensor is bounded by a dimension-dependent multiple of the
second metric jet. In this formula C₂ can vary from one point to another. -/
theorem riemannCurvatureNorm_le_of_chart_jet_bounds [T2Space M] [I.Boundaryless]
    [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M) (x : M)
    {C₀ C₁ C₂ K : ℝ} (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hK : 0 ≤ K)
    (hg₀ : ∀ i j, |chartGramMatrix g x x i j| ≤ C₀)
    (hg₁ : ∀ i l m, |partialDeriv i (chartGramOnE g x l m) (extChartAt I x x)| ≤ C₁)
    (hg₂ : ∀ i j l m, |partialDeriv i (partialDeriv j (chartGramOnE g x l m))
      (extChartAt I x x)| ≤ C₂)
    (hgi : ∀ i j, |chartInvGramOnE g x i j (extChartAt I x x)| ≤ K) :
    let d : ℝ := Module.finrank ℝ E
    riemannCurvatureNorm g x ≤ d ^ 5 * K ^ 2 * C₀ *
      (24 * d ^ 3 * K ^ 2 * C₁ ^ 2 + 6 * d * K * C₂) := by
  let n := Module.finrank ℝ E
  let d := (n : ℝ)
  let J := Analysis.jetRiemannBound n C₁ C₂ K
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hJ : J = 24 * d ^ 3 * K ^ 2 * C₁ ^ 2 + 6 * d * K * C₂ := by
    dsimp [J, d, Analysis.jetRiemannBound]
    ring
  have hJpos : 0 ≤ J := by rw [hJ]; positivity
  have hbound := curvDerivNorm_zero_le_of_centralChart_component_bounds g x hK
    (mul_nonneg hd (mul_nonneg h₀ hJpos)) (chartInvGramOnE_metricInverseInBasis g x) hgi
    (abs_metricRm04StandardAt_centeredChartBasis_le_of_jetBounds g x h₀ h₁ hK
      hg₀ hg₁ hg₂ hgi)
  change riemannCurvatureNorm g x ≤ Real.sqrt (d ^ 4 * (d ^ 4 * (K ^ 4 * (d * (C₀ * J)) ^ 2)))
    at hbound
  change _ ≤ d ^ 5 * K ^ 2 * C₀ * _
  rw [← hJ]
  apply hbound.trans
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by ring_nf; exact le_rfl⟩

end DifferentialGeometry
