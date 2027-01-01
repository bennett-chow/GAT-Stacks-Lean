/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityTimeBaireMixed
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Operator.Laplacian.VossWeylFormula

/-! # The actual slice Laplacian on a Baire set of times -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A chart derivative bound scales with the lengths of the two basis vectors.
The model basis in general normed coordinates need not be orthonormal. -/
theorem regularityTimeDifferenceBoundSet_hessian_norm_le
    {T : Type*} {u : T → E → ℝ} {K : Set E} {m : ℕ} {t : T}
    (ht : t ∈ regularityTimeDifferenceBoundSet u K m) (hu : ContDiff ℝ (⊤ : ℕ∞) (u t))
    {x : E} (hx : x ∈ interior K) : ‖fderiv ℝ (fderiv ℝ (u t)) x‖ ≤ 3*m := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  exact regularityTimeDifferenceBoundSet_mixed_fderiv_le ht hu hx v w hv.le hw.le

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M]

/-- An explicit continuous coefficient bound for the chart Laplacian of a
slice with controlled first and second coordinate derivatives. -/
def regularityChartLaplacianCost (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α : M) (m : ℕ)
    (z : E) : ℝ :=
  ∑ i, ∑ j, |chartInvGramOnE (I := 𝓘(ℝ, E)) g α i j z| *
    (3*m*‖chartModelBasis E i‖*‖chartModelBasis E j‖ +
      ∑ k, |chartChristoffel (I := 𝓘(ℝ, E)) g α i j k z| * (m*‖chartModelBasis E k‖))

/-- The metric may be evaluated at a different time from the controlled slice.
This is the Laplacian of the frozen endpoint function appearing in the gap estimate. -/
theorem laplacian_le_regularityChartLaplacianCost
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (α x : M) (hx : x ∈ (chartAt E α).source)
    {T : Type*} {u : T → E → ℝ} {K : Set E} {m : ℕ} {t : T}
    (ht : t ∈ regularityTimeDifferenceBoundSet u K m) (hu : ContDiff ℝ (⊤ : ℕ∞) (u t))
    (hz : extChartAt 𝓘(ℝ, E) α x ∈ interior K)
    {v : M → ℝ} (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ v)
    (heq : scalarOnE (I := 𝓘(ℝ, E)) α v =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) α x)] u t) :
    |laplacian (LeviCivita g) g v x| ≤
      regularityChartLaplacianCost g α m (extChartAt 𝓘(ℝ, E) α x) := by
  let z := extChartAt 𝓘(ℝ, E) α x
  let f := scalarOnE (I := 𝓘(ℝ, E)) α v
  have hsrc : x ∈ (extChartAt 𝓘(ℝ, E) α).source := by simpa only [extChartAt_source] using hx
  have hreg : ContDiffAt ℝ ∞ f z := (scalarOnE_contDiffOn (I := 𝓘(ℝ, E)) α hv).contDiffAt
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) α).mem_nhds
      ((extChartAt 𝓘(ℝ, E) α).map_source hsrc))
  have hg : ‖fderiv ℝ f z‖ ≤ m := by
    rw [heq.fderiv_eq (𝕜 := ℝ)]
    exact regularityTimeDifferenceBoundSet_fderiv_le ht hz
  have hh : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ 3*m := by
    rw [(heq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)]
    exact regularityTimeDifferenceBoundSet_hessian_norm_le ht hu hz
  have hpartial (k : Fin (Module.finrank ℝ E)) :
      |partialDeriv k f z| ≤ m*‖chartModelBasis E k‖ :=
    ((fderiv ℝ f z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
  have hsecond (i j : Fin (Module.finrank ℝ E)) :
      |chartIteratedPartialDeriv (I := 𝓘(ℝ, E)) α v i j z| ≤
        3*m*‖chartModelBasis E i‖*‖chartModelBasis E j‖ := by
    rw [chartIteratedPartialDeriv_def,
      DifferentialGeometry.Analysis.Calculus.partialDeriv_partialDeriv_eq_iteratedFDeriv_two
        f hreg i j, iteratedFDeriv_two_apply]
    let B := fderiv ℝ (fderiv ℝ f) z
    exact ((B _).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))) (norm_nonneg _))
  rw [laplacian_eq_chart_hessian_trace g α hv hx]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  change _ ≤ |chartInvGramOnE (I := 𝓘(ℝ, E)) g α i j z| * _
  rw [chartInvGramOnE_def, (extChartAt 𝓘(ℝ, E) α).left_inv hsrc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [chartHessianTensor_def]
  apply (abs_sub _ _).trans (add_le_add (hsecond i j) ?_)
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hpartial k) (abs_nonneg _)

end RicciFlow.VolumeDichotomy
