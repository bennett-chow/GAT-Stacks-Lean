/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.HamiltonNormalizationLimit
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import RicciFlow.Geometry.Operator.IntrinsicHessian

/-! # The two strong splitting defects from the metric and coordinate jets -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- At a chart point the first two spatial derivatives of the signed coordinates,
together with the inverse metrics and Christoffel symbols, give convergence
of both intrinsic defects used in the localized energy argument. -/
theorem closedLine_splitting_defects_of_spatial_jets
    (g : ℕ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (f : ℕ → M → ℝ) (u : M → ℝ) (x : M)
    (hf : ∀ᶠ n in atTop, ContMDiff I 𝓘(ℝ) ∞ (f n)) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hG : ∀ i j, Tendsto (fun n => chartInvGramMatrix (g n) x x i j) atTop
      (𝓝 (chartInvGramMatrix g₀ x x i j)))
    (hΓ : ∀ i j k, Tendsto (fun n => chartChristoffel (g n) x i j k (extChartAt I x x))
      atTop (𝓝 (chartChristoffel g₀ x i j k (extChartAt I x x))))
    (hd : ∀ i, Tendsto (fun n => partialDeriv (E := E) i (scalarOnE (I := I) x (f n))
      (extChartAt I x x)) atTop (𝓝 (partialDeriv i (scalarOnE (I := I) x u) (extChartAt I x x))))
    (hdd : ∀ i j, Tendsto (fun n => chartIteratedPartialDeriv (I := I) x (f n) i j
      (extChartAt I x x)) atTop
      (𝓝 (chartIteratedPartialDeriv (I := I) x u i j (extChartAt I x x)))) :
    Tendsto (fun n => |normGradSqFun (g n) (f n) x - 1|) atTop
        (𝓝 |normGradSqFun g₀ u x - 1|) ∧
      Tendsto (fun n => normSq0S (g n) x 2 (hessTensorAt (g n) (f n) x))
        atTop (𝓝 (normSq0S g₀ x 2 (hessTensorAt g₀ u x))) := by
  have hgrad := tendsto_normGradSqFun_of_chart g g₀ f u x (mem_chart_source H x)
    (hf.mono fun _ hn => (hn.mdifferentiable (by simp)).mdifferentiableAt)
    ((hu.mdifferentiable (by simp)).mdifferentiableAt) hG hd
  refine ⟨(hgrad.sub_const 1).abs, ?_⟩
  have hc (i j : Fin (Module.finrank ℝ E)) : Tendsto
      (fun n => chartHessianTensor (g n) x (f n) i j x) atTop
      (𝓝 (chartHessianTensor g₀ x u i j x)) :=
    (hdd i j).sub (tendsto_finsetSum _ fun k _ => (hΓ i j k).mul (hd k))
  have he (G : SmoothRiemannianMetric I M) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ) ∞ v) :
      normSq0S G x 2 (hessTensorAt G v x) = chartHessFrobeniusSq G v x := by
    rw [← hessianSec_eq_hessTensorAt G hv x]
    exact hessSec_normSq G hv x
  rw [he g₀ hu]
  apply Tendsto.congr' (hf.mono fun n hn => (he (g n) hn).symm)
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
      (((hG i k).mul (hG j l)).mul (hc i j)).mul (hc k l)

end RicciFlow.VolumeDichotomy
