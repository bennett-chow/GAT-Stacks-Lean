/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

/-! # Passing actual scalar coordinate jets to a parallel unit gradient

This is the checked identification step after extraction of scalar function
jets. It does not assume a pre-existing parallel vector field or a splitting.
-/
noncomputable section
open Bundle Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {α : Type*} {l : Filter α}

/-- The Hessian convergence follows from genuine scalar 2-jets and connection coefficients. -/
theorem centeredLimit_hessian_of_coordinate_jets
    (g : α → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (u : α → M → ℝ) (uLim : M → ℝ) (x : M)
    (hΓ : ∀ i j k, Tendsto (fun a => chartChristoffel (g a) x i j k (extChartAt I x x)) l
      (𝓝 (chartChristoffel gLim x i j k (extChartAt I x x))))
    (hd : ∀ k, Tendsto (fun a => partialDeriv k (scalarOnE (I := I) x (u a)) (extChartAt I x x)) l
      (𝓝 (partialDeriv k (scalarOnE (I := I) x uLim) (extChartAt I x x))))
    (hdd : ∀ i j, Tendsto
      (fun a => chartIteratedPartialDeriv (I := I) x (u a) i j (extChartAt I x x)) l
      (𝓝 (chartIteratedPartialDeriv (I := I) x uLim i j (extChartAt I x x))))
    (v w : TangentSpace I x) :
    Tendsto (fun a => hessFun (g a) (u a) x v w) l (𝓝 (hessFun gLim uLim x v w)) := by
  simp only [hessFun_apply, chartHessianTensor_def]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  apply tendsto_const_nhds.mul
  exact (hdd i j).sub (tendsto_finsetSum Finset.univ (fun k _ => (hΓ i j k).mul (hd k)))

/-- The actual squared gradient norm converges from inverse metric and scalar first jets. -/
theorem centeredLimit_gradient_sq_of_coordinate_jets
    (g : α → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (u : α → M → ℝ) (uLim : M → ℝ) (x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hxint : extChartAt I x x ∈ interior (extChartAt I x).target)
    (hInv : ∀ i j, Tendsto (fun a => chartInvGramMatrix (g a) x x i j) l
      (𝓝 (chartInvGramMatrix gLim x x i j)))
    (hd : ∀ k, Tendsto (fun a => partialDeriv k (scalarOnE (I := I) x (u a)) (extChartAt I x x)) l
      (𝓝 (partialDeriv k (scalarOnE (I := I) x uLim) (extChartAt I x x)))) :
    Tendsto (fun a => normGradSqFun (g a) (u a) x) l (𝓝 (normGradSqFun gLim uLim x)) := by
  simp_rw [normGradSqFun_eq_chartInvGram_sum _ x hx hxint]
  exact tendsto_finsetSum Finset.univ (fun k _ =>
    tendsto_finsetSum Finset.univ (fun i _ => ((hInv k i).mul (hd i)).mul (hd k)))

variable [I.Boundaryless] [T2Space M] [NeBot l]

/-- Vanishing Hessian and unit-gradient estimates identify a parallel unit limit direction. -/
theorem centeredLimit_parallel_unit_gradient
    (g : α → SmoothRiemannianMetric I M) (gLim : SmoothRiemannianMetric I M)
    (u : α → C^∞⟮I, M; ℝ⟯) (uLim : C^∞⟮I, M; ℝ⟯) (x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet)
    (hxint : extChartAt I x x ∈ interior (extChartAt I x).target)
    (hInv : ∀ i j, Tendsto (fun a => chartInvGramMatrix (g a) x x i j) l
      (𝓝 (chartInvGramMatrix gLim x x i j)))
    (hΓ : ∀ i j k, Tendsto (fun a => chartChristoffel (g a) x i j k (extChartAt I x x)) l
      (𝓝 (chartChristoffel gLim x i j k (extChartAt I x x))))
    (hd : ∀ k, Tendsto (fun a => partialDeriv k (scalarOnE (I := I) x (u a)) (extChartAt I x x)) l
      (𝓝 (partialDeriv k (scalarOnE (I := I) x uLim) (extChartAt I x x))))
    (hdd : ∀ i j, Tendsto
      (fun a => chartIteratedPartialDeriv (I := I) x (u a) i j (extChartAt I x x)) l
      (𝓝 (chartIteratedPartialDeriv (I := I) x uLim i j (extChartAt I x x))))
    (hgrad : Tendsto (fun a => normGradSqFun (g a) (u a) x) l (𝓝 1))
    (hhess : ∀ v w : TangentSpace I x,
      Tendsto (fun a => hessFun (g a) (u a) x v w) l (𝓝 0)) :
    normGradSqFun gLim uLim x = 1 ∧
      ∀ v : TangentSpace I x, (LeviCivita gLim).toFun (gradFun gLim uLim) x v = 0 := by
  have hn := centeredLimit_gradient_sq_of_coordinate_jets g gLim
    (fun a => u a) uLim x hx hxint hInv hd
  refine ⟨tendsto_nhds_unique hn hgrad, ?_⟩
  intro v
  have hzero (w : TangentSpace I x) : hessFun gLim uLim x v w = 0 :=
    tendsto_nhds_unique (centeredLimit_hessian_of_coordinate_jets g gLim
      (fun a => u a) uLim x hΓ hd hdd v w) (hhess v w)
  by_contra hne
  have hp := gLim.pos x ((LeviCivita gLim).toFun (gradFun gLim uLim) x v) hne
  have hz := hzero ((LeviCivita gLim).toFun (gradFun gLim uLim) x v)
  rw [hessFun_eq_cov_grad gLim uLim.contMDiff] at hz
  linarith

end RicciFlow.VolumeDichotomy
