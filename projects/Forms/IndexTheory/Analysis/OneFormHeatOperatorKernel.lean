import IndexTheory.Analysis.OneFormHeatOperatorContinuity
import IndexTheory.Geometry.WhitneyFormOperator

/-! # Differential operators applied to the actual one-form heat kernel -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
variable (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
  (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)

private local instance oneInputFiniteDimensional :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 1)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
private def oneFormEvaluationLinear (k : ℕ) (x : M) :
    DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ]
      EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ where
  toFun α := W.formVec k α x
  map_add' α β := by simp only [Whitney.Data.formVec, DifferentialForm.add_apply]; rfl
  map_smul' c α := by simp only [Whitney.Data.formVec, DifferentialForm.smul_apply]; rfl

/-- Apply a linear operator on smooth forms to each actual heat-kernel column,
then read its output in Whitney coordinates. The family is zero at nonpositive times. -/
def oneFormHeatOperatorKernel {k : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M 1 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k)
    (t : ℝ) (x y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  if ht : 0 < t then
    LinearMap.toContinuousLinearMap ((oneFormEvaluationLinear W k x).comp
      (S.comp ((smoothOneFormHeatSemigroup g o (t / 2) (half_pos ht)).comp
        ((oneFormHeatEvaluationAdjoint g o (t / 2) (half_pos ht) y).toLinearMap.comp
          (W.ρ 1 y).toLinearMap))))
  else 0

/-- The positive-time operator kernel uses the actual smooth heat column. -/
theorem oneFormHeatOperatorKernel_apply {k : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M 1 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k)
    {t : ℝ} (ht : 0 < t) (x y : M)
    (b : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ) :
    oneFormHeatOperatorKernel g o W S t x y b =
      W.formVec k (S (oneFormHeatKernelColumn g o t ht y (W.ρ 1 y b))) x := by
  rw [oneFormHeatOperatorKernel, dite_eq_left ht]
  rfl

/-- The totalized operator kernel vanishes at nonpositive times. -/
theorem oneFormHeatOperatorKernel_eq_zero {k : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M 1 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k)
    {t : ℝ} (ht : t ≤ 0) (x y : M) :
    oneFormHeatOperatorKernel g o W S t x y = 0 := by
  exact dite_eq_right (not_lt.mpr ht)

/-- An intrinsic finite-order differential bound gives joint positive-time
continuity of the actual operator kernel in operator norm. -/
theorem continuousOn_oneFormHeatOperatorKernel_of_jet_bound {k : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M 1 →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M k)
    (N : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ (α : DifferentialForm 𝓘(ℝ, E) M 1) (x : M),
      metricExteriorInnerAt g x (S α x) (S α x) ≤
        C * ∑ i ∈ Finset.range N, riemannianFiberNormSq g 0 (1 + i) x
          ((iteratedCovGrad g 0 1 i (smoothFormToTensor g α)).toSection x)) :
    ContinuousOn (fun q : ℝ × M × M =>
      oneFormHeatOperatorKernel g o W S q.1 q.2.1 q.2.2) (Ioi 0 ×ˢ univ) := by
  rw [continuousOn_clm_apply]
  intro b
  refine (continuousOn_formVec_operator_oneFormHeatKernel_of_jet_bound g o W S N hC hS
    (W.constForm 1 b)).congr ?_
  intro q hq
  have ht : 0 < q.1 := hq.1
  dsimp only
  rw [dite_eq_left ht, oneFormHeatOperatorKernel_apply g o W S hq.1]
  rfl

end IndexTheory.Analysis
