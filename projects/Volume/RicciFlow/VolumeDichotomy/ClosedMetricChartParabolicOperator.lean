/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Operator.GeneratorChart
import RicciFlow.VolumeDichotomy.ClosedClassicalConjugateEquationAcrossTheSpatialDefect
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
import DifferentialGeometry.Analysis.Calculus.SecondDerivative.Prod

/-! # The geometric heat operator in the coordinates of the removability theorem -/
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev ι := Fin (Module.finrank ℝ V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M]

omit [T2Space M] in
/-- The coefficients needed for removal of the spatial defect are smooth for a
jointly smooth metric. The principal matrix is positive definite at every chart point. -/
theorem metric_chart_heat_coefficients (g : ℝ → SmoothRiemannianMetric (𝓡 4) M)
    {J : Set ℝ} (hJ : IsOpen J)
    (smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 4)) ((𝓡 4).prod 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2,(g p.1).inner p.2⟩ : TotalSpace (V →L[ℝ] V →L[ℝ] ℝ)
        (fun x => TangentSpace (𝓡 4) x →L[ℝ] TangentSpace (𝓡 4) x →L[ℝ] ℝ))) (J ×ˢ univ))
    (α : M) :
    let Ω := J ×ˢ (extChartAt (𝓡 4) α).target
    let A (z : ℝ × V) : Matrix ι ι ℝ := fun i j => chartInvGramOnE (g z.1) α i j z.2
    let β (z : ℝ × V) (i : ι) := -chartLaplacianDrift (g z.1) α i z.2
    (∀ i j, ContDiffOn ℝ ∞ (fun z => A z i j) Ω) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun z => β z i) Ω) ∧ ∀ z ∈ Ω, (A z).PosDef := by
  intro Ω A β
  refine ⟨fun i j => ?_,fun i => (contDiffOn_chartLaplacianDrift_metricFamily g hJ smooth α i).neg,
    fun z hz => chartInvGramOnE_posDef (g z.1) α hz.2⟩
  simpa only [(isOpen_extChartAt_target (I := 𝓡 4) α).interior_eq] using
    chartInvGramOnE_contDiffOn_of_contMDiffOn g smooth α i j

/-- In a preferred manifold chart, the parabolic residual is the physical scalar
time derivative minus the Levi-Civita Laplacian, plus the stated zeroth-order term.
The slice need only be smooth on a neighborhood of the given point. -/
theorem metric_chart_parabolic_residual_eq_deriv_sub_laplacian
    (g : ℝ → SmoothRiemannianMetric (𝓡 4) M) (u c : ℝ → M → ℝ) (α : M) (t : ℝ)
    (y : V) (hy : y ∈ (extChartAt (𝓡 4) α).target)
    {U : Set M} (op : IsOpen U) (hyU : (extChartAt (𝓡 4) α).symm y ∈ U)
    (slice : ContMDiffOn (𝓡 4) 𝓘(ℝ) 2 (u t) U) :
    let x := (extChartAt (𝓡 4) α).symm y
    let ψ (z : ℝ × V) := scalarOnE (I := 𝓡 4) α (u z.1) z.2
    let A (z : ℝ × V) : Matrix ι ι ℝ := fun i j => chartInvGramOnE (g z.1) α i j z.2
    let β (z : ℝ × V) (i : ι) := -chartLaplacianDrift (g z.1) α i z.2
    ContDiffAt ℝ ∞ ψ (t,y) →
      chartParabolicResidual A β (fun z => scalarOnE (I := 𝓡 4) α (c z.1) z.2) ψ (t,y) =
        deriv (fun s => u s x) t - laplacian (LeviCivita (g t)) (g t) (u t) x + c t x * u t x := by
  intro x ψ A β joint
  let f := scalarOnE (I := 𝓡 4) α (u t)
  have smooth : ContDiffAt ℝ ∞ f y :=
    joint.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have first (i : ι) : partialDeriv i f y = fderiv ℝ ψ (t,y) (0,chartModelBasis V i) := by
    change fderiv ℝ (fun w => ψ (t,w)) y _ = _
    rw [fderiv_const_prod (joint.differentiableAt (by simp))]
    rfl
  have second (i j : ι) : partialDeriv i (partialDeriv j f) y =
      fderiv ℝ (fderiv ℝ ψ) (t,y) (0,chartModelBasis V i) (0,chartModelBasis V j) := by
    rw [partialDeriv_partialDeriv_eq_iteratedFDeriv_two f smooth,iteratedFDeriv_two_apply]
    exact fderiv_fderiv_const_prod_apply (joint.of_le (by simp)) _ _
  have clock : deriv (fun s => u s x) t = fderiv ℝ ψ (t,y) (1,0) :=
    by
      have dh : HasFDerivAt ψ (fderiv ℝ ψ (t,y)) (t,y) :=
        (joint.differentiableAt (by simp)).hasFDerivAt
      exact (dh.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  have lap := scalarOnE_generator_eq_coordinateSecondOrderOperator (g t) (fun _ => 0) α op
    slice hy hyU
  change laplacian (LeviCivita (g t)) (g t) (u t) x - 0 * u t x =
    coordinateSecondOrderOperator (chartInvGramOnE (g t) α) (chartLaplacianDrift (g t) α)
      (fun _ => -(0 : ℝ)) f y at lap
  simp only [coordinateSecondOrderOperator,neg_zero,zero_mul,sub_zero,add_zero] at lap
  simp_rw [second,first] at lap
  rw [lap,clock]
  simp only [chartParabolicResidual,β,A,neg_mul,Finset.sum_neg_distrib]
  dsimp only [ψ,scalarOnE,x]
  ring

end RicciFlow.VolumeDichotomy
