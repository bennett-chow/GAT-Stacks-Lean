/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMetricChartParabolicOperator
import DifferentialGeometry.Geometry.Operator.Gradient.Basic

/-! # The drift of the soliton heat operator in a fixed spatial chart -/

noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

private abbrev V := EuclideanSpace ℝ (Fin 4)
private abbrev ι := Fin (Module.finrank ℝ V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M] [T2Space M]

omit [T2Space M] in
/-- The spatial coefficients of the soliton drift on a metric model, multiplied by
the signed inverse-age factor, are jointly smooth on the chosen chart. -/
theorem soliton_chart_drift_coefficients (g : SmoothRiemannianMetric (𝓡 4) M)
    (f : C^∞⟮𝓡 4, M; ℝ⟯) (α : M) {J : Set ℝ} (k : ℝ → ℝ)
    (hk : ContDiffOn ℝ ∞ k J) (i : ι) :
    ContDiffOn ℝ ∞ (fun z : ℝ × V => k z.1 * chartCoeffOnE α (gradG g f) i z.2)
      (J ×ˢ (extChartAt (𝓡 4) α).target) :=
  (hk.comp contDiffOn_fst fun _ h => h.1).mul
    ((chartCoeffOnE_contDiffOn α (gradG g f) i).comp contDiffOn_snd fun _ h => h.2)

/-- In the fixed spatial coordinates the additional transport term acts on the
actual scalar by differentiation along the gradient of the model potential. The
signed time multiplier permits both the physical clock and backward age. -/
theorem soliton_chart_heat_residual_with_gradient_drift
    (g : ℝ → SmoothRiemannianMetric (𝓡 4) M) (g₁ : SmoothRiemannianMetric (𝓡 4) M)
    (f : C^∞⟮𝓡 4, M; ℝ⟯) (u c : ℝ → M → ℝ) (k : ℝ → ℝ) (α : M) (t : ℝ)
    (y : V) (hy : y ∈ (extChartAt (𝓡 4) α).target)
    {U : Set M} (op : IsOpen U) (hyU : (extChartAt (𝓡 4) α).symm y ∈ U)
    (slice : ContMDiffOn (𝓡 4) 𝓘(ℝ) 2 (u t) U) :
    let x := (extChartAt (𝓡 4) α).symm y
    let ψ (z : ℝ × V) := scalarOnE (I := 𝓡 4) α (u z.1) z.2
    let A (z : ℝ × V) : Matrix ι ι ℝ := fun i j => chartInvGramOnE (g z.1) α i j z.2
    let β (z : ℝ × V) (i : ι) := -chartLaplacianDrift (g z.1) α i z.2 +
      k z.1 * chartCoeffOnE α (gradG g₁ f) i z.2
    ContDiffAt ℝ ∞ ψ (t,y) →
      chartParabolicResidual A β (fun z => scalarOnE (I := 𝓡 4) α (c z.1) z.2) ψ (t,y) =
        deriv (fun s => u s x) t - laplacian (LeviCivita (g t)) (g t) (u t) x +
          c t x * u t x + k t * tangentSectionAction (gradG g₁ f) (u t) x := by
  intro x ψ A β joint
  let X := gradG g₁ f
  let e := extChartAt (𝓡 4) α
  have ey : e x = y := e.right_inv hy
  have src : x ∈ (chartAt V α).source := by
    exact (extChartAt_source (I := 𝓡 4) α) ▸ (e.map_target hy)
  have spatial : DifferentiableAt ℝ (scalarOnE (I := 𝓡 4) α (u t)) y :=
    (joint.comp y (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have term (i : ι) :
      mfderiv (𝓡 4) 𝓘(ℝ) (u t) x (chartBasisVecFiber (I := 𝓡 4) α i x) =
        fderiv ℝ ψ (t,y) (0,chartModelBasis V i) := by
    have d := mfderiv_chart_diff (I := 𝓡 4) α src (ey.symm ▸ spatial) i
    change _ = partialDeriv i (scalarOnE (I := 𝓡 4) α (u t)) (e x) at d
    rw [ey] at d
    rw [d]
    change fderiv ℝ (fun w => ψ (t,w)) y _ = _
    rw [fderiv_const_prod (joint.differentiableAt (by simp))]
    rfl
  have drift : tangentSectionAction X (u t) x =
      ∑ i, chartCoeffOnE α X i y * fderiv ℝ ψ (t,y) (0,chartModelBasis V i) := by
    rw [tangentSectionAction_def,chartCoeff_recompose (I := 𝓡 4) α X
      (extChartAt_symm_mem_trivializationAt_baseSet α hy),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,term]
    rfl
  have metricPart := metric_chart_parabolic_residual_eq_deriv_sub_laplacian g u c α t y hy
    op hyU slice joint
  change chartParabolicResidual A _ _ ψ (t,y) = _ at metricPart
  rw [← metricPart,drift]
  simp only [chartParabolicResidual,β,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc,X]
  ring

end RicciFlow.VolumeDichotomy
