import IndexTheory.Analysis.BilinearComponents
import IndexTheory.Analysis.InverseMatrixBounds
import IndexTheory.Geometry.MetricChartCoefficients
import DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Actual inverse-Gram bounds from exterior metric coefficient decay -/
set_option autoImplicit false
noncomputable section
open Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Topology Manifold ContDiff Matrix.Norms.Elementwise
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup
    ((E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
    (E := E →L[ℝ] E →L[ℝ] ℝ)
    (F := Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)

/-- Zeroth-order Euclidean coefficient decay alone supplies a single bound on
all entries of the actual inverse Gram matrix beyond a produced late radius.
The fixed chart basis need not be orthonormal. -/
theorem exists_late_inverseGram_bound_of_coefficient_decay
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    {C τ R₀ : ℝ} (hτ : 0 < τ)
    (hdecay : ∀ x : U, R₀ ≤ ‖(x : E)‖ →
      ‖metricCoefficientsOnOpen U g x - (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ)‖ ≤
        C * ‖(x : E)‖ ^ (-τ)) :
    ∃ R₁ A : ℝ, R₀ ≤ R₁ ∧ 0 ≤ A ∧ ∀ α x : U, R₁ ≤ ‖(x : E)‖ →
      ∀ i j : Fin (Module.finrank ℝ E), |chartInvGramOnE g α i j x| ≤ A := by
  let b := chartModelBasis E
  let L := bilinearComponentMap b
  let B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hLB : L B = Matrix.gram ℝ b := by ext i j; rfl
  obtain ⟨ε,A,hε,hA,hnear⟩ := exists_inverse_bound_of_near_gram b
  have hlim : Tendsto (fun R : ℝ => (‖L‖ * C) * R ^ (-τ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hτ).const_mul (‖L‖ * C)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max R₀ R,A,le_max_left _ _,hA,fun α x hx i j => ?_⟩
  have hx₀ : R₀ ≤ ‖(x : E)‖ := (le_max_left _ _).trans hx
  have hxR : R ≤ ‖(x : E)‖ := (le_max_right _ _).trans hx
  have hclose : ‖L (metricCoefficientsOnOpen U g x) - Matrix.gram ℝ b‖ < ε := by
    rw [← hLB,← map_sub]
    calc
      ‖L (metricCoefficientsOnOpen U g x - B)‖ ≤
          ‖L‖ * ‖metricCoefficientsOnOpen U g x - B‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (C * ‖(x : E)‖ ^ (-τ)) :=
        mul_le_mul_of_nonneg_left (hdecay x hx₀) (norm_nonneg _)
      _ = (‖L‖ * C) * ‖(x : E)‖ ^ (-τ) := by ring
      _ < ε := hR _ hxR
  have hgram : chartGramMatrix g α x = L (metricCoefficientsOnOpen U g x) := by
    ext i j
    rw [chartGramMatrix_apply]
    change g.inner x (chartBasisVecFiber α i x) (chartBasisVecFiber α j x) =
      metricCoefficientsOnOpen U g x (b i) (b j)
    rw [metricCoefficientsOnOpen_apply]
    simp only [chartBasisVecFiber,symmL_opens_model]
    rfl
  rw [chartInvGramOnE_def,extChartAt_opens_symm_apply,chartInvGramMatrix,hgram]
  exact hnear _ hclose i j

end IndexTheory
