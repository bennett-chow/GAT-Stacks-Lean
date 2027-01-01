import IndexTheory.Geometry.MetricCoefficientDecay
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
import DifferentialGeometry.Topology.Manifold.OpenSubtypeModel
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-! # Actual Euclidean chart coefficients and their exterior extensions -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In the inherited chart on a Euclidean open set, the actual Gram coefficient
is evaluation of the metric's Euclidean coefficient field in the fixed basis. -/
theorem chartGramOnE_eq_metricCoefficientsOnOpen
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (α x : U) (i j : Fin (Module.finrank ℝ E)) :
    chartGramOnE g α i j (x : E) =
      metricCoefficientsOnOpen U g x (chartModelBasis E i) (chartModelBasis E j) := by
  rw [chartGramOnE_def,extChartAt_opens_symm_apply,chartGramMatrix_apply,
    metricCoefficientsOnOpen_apply]
  simp only [chartBasisVecFiber,symmL_opens_model]
  rfl

/-- The coefficient identification holds on an actual neighborhood, so its
first and second derivatives refer to exactly the same metric jet. -/
theorem chartGramOnE_eventuallyEq_metricCoefficientsOnOpen
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (α x : U) (i j : Fin (Module.finrank ℝ E)) :
    chartGramOnE g α i j =ᶠ[𝓝 (x : E)]
      (fun y => metricCoefficientsOnOpen U g y (chartModelBasis E i) (chartModelBasis E j)) := by
  filter_upwards [U.isOpen.mem_nhds x.property] with y hy
  exact chartGramOnE_eq_metricCoefficientsOnOpen U g α ⟨y,hy⟩ i j

/-- The actual bilinear coefficient field is smooth at every point of its
open metric domain; no regularity of its extension across the boundary is used. -/
theorem contDiffAt_metricCoefficientsOnOpen
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U) (x : U) :
    ContDiffAt ℝ ∞ (metricCoefficientsOnOpen U g) (x : E) := by
  let b := chartModelBasis E
  have hentry (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun y => metricCoefficientsOnOpen U g y (b i) (b j)) U := by
    have hc := chartGramOnE_contDiffOn g x i j
    rw [extChartAt_opens_target] at hc
    apply hc.congr
    intro y hy
    exact (chartGramOnE_eq_metricCoefficientsOnOpen U g x ⟨y,hy⟩ i j).symm
  have hcoeff : ContDiffOn ℝ ∞ (metricCoefficientsOnOpen U g) U := by
    apply contDiffOn_clm_apply.mpr
    intro v
    apply contDiffOn_clm_apply.mpr
    intro w
    have heq : (fun y => metricCoefficientsOnOpen U g y v w) =
        fun y => ∑ i, ∑ j, (b.repr v i) * (b.repr w j) *
          metricCoefficientsOnOpen U g y (b i) (b j) := by
      funext y
      calc
        metricCoefficientsOnOpen U g y v w =
            metricCoefficientsOnOpen U g y
              (∑ i, (b.repr v i) • b i) (∑ j, (b.repr w j) • b j) := by
          rw [b.sum_repr,b.sum_repr]
        _ = _ := by
          simp only [map_sum,map_smul,sum_apply,
            smul_apply,Finset.mul_sum,smul_eq_mul,mul_assoc]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    rw [heq]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      contDiffOn_const.mul (hentry i j)
  exact hcoeff.contDiffAt (U.isOpen.mem_nhds x.property)

end IndexTheory
