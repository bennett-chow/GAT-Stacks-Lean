import RicciFlow.CheegerNaber2015.CodimensionTwo.SmoothCoefficients.Metric
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.RicciFlatLimit

/-! Identification of native Levi-Civita and Ricci tensors of the coefficient metric. -/
noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor.Coordinates Tensor0SBundle

variable {n : ℕ} {s r : ℝ} {G : C(coordinateBall n r, MetricCoefficients n)}
  {hsr : s ≤ r} {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)}

private theorem coefficient_gram (hg : IsCoefficientMetric G hsr g) (a z : coordinateBall n s) :
    chartGramMatrix g a z = limitMatrix G z := by
  ext i j
  rw [chartGramMatrix_apply, chartBasisVecFiber_coordinateBall, chartBasisVecFiber_coordinateBall]
  refine (hg z (modelBasis n i) (modelBasis n j)).trans ?_
  exact (parameterScalar_apply (fun w => G w (modelBasis n i) (modelBasis n j))
    ⟨z, ball_subset_ball hsr z.property⟩).symm

private theorem coefficient_gramOnE (hg : IsCoefficientMetric G hsr g)
    (a : coordinateBall n s) (i j : ModelIndex n) :
    EqOn (chartGramOnE g a i j) (limitEntry G i j) (ball 0 s) := by
  intro x hx
  let z : coordinateBall n s := ⟨x, hx⟩
  rw [chartGramOnE_def, show (extChartAt (𝓡 n) a).symm x = z from
    extChartAt_opens_symm_apply (coordinateBall n s) a z, coefficient_gram hg a z]
  rfl

private theorem coefficient_inverseOnE (hg : IsCoefficientMetric G hsr g)
    (a : coordinateBall n s) (i j : ModelIndex n) :
    EqOn (chartInvGramOnE g a i j) (limitInverseEntry G i j) (ball 0 s) := by
  intro x hx
  let z : coordinateBall n s := ⟨x, hx⟩
  change chartInvGramMatrix g a ((extChartAt (𝓡 n) a).symm x) i j = _
  rw [show (extChartAt (𝓡 n) a).symm x = z from
    extChartAt_opens_symm_apply (coordinateBall n s) a z]
  simp only [chartInvGramMatrix, coefficient_gram hg]
  rfl

theorem IsCoefficientMetric.contDiffOn_inverse (hg : IsCoefficientMetric G hsr g)
    (i j : ModelIndex n) : ContDiffOn ℝ ∞ (limitInverseEntry G i j) (ball 0 s) := by
  intro x hx
  let z : coordinateBall n s := ⟨x, hx⟩
  have H := chartInvGramOnE_contDiffOn g z i j
  rw [DifferentialGeometry.extChartAt_opens_target] at H
  exact (H.congr (coefficient_inverseOnE hg z i j).symm) x hx

private theorem coefficient_christoffel (hg : IsCoefficientMetric G hsr g)
    (a : coordinateBall n s) (i j k : ModelIndex n) :
    EqOn (chartChristoffel g a i j k) (limitConnection G i j k) (ball 0 s) := by
  intro x hx
  let z : coordinateBall n s := ⟨x, hx⟩
  rw [chartChristoffel_def]
  unfold limitConnection parameterChristoffel
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [show chartInvGramMatrix g a ((extChartAt (𝓡 n) a).symm x) k l = _ from
    coefficient_inverseOnE hg a k l hx,
    partialDeriv_eqOn (coefficient_gramOnE hg a l j) i hx,
    partialDeriv_eqOn (coefficient_gramOnE hg a l i) j hx,
    partialDeriv_eqOn (coefficient_gramOnE hg a i j) l hx]

/-- The classical Ricci expression for the limiting coefficient functions computes the
actual Ricci tensor of their smooth metric at every parameter point. -/
theorem IsCoefficientMetric.parameterRicci_eq (hg : IsCoefficientMetric G hsr g)
    (z : coordinateBall n s) (i k : ModelIndex n) :
    parameterRicci (limitConnection G) i k z =
      ricciTensor g z (modelBasis n i) (modelBasis n k) := by
  have H := ricciTensor_chartBasisVec_alpha_eq g z i k
    (self_mem_chartLeviCivitaGoodSet (I := 𝓡 n) (α := z))
  rw [chartBasisVecFiber_coordinateBall, chartBasisVecFiber_coordinateBall] at H
  rw [H]
  change _ = chartRicciTensor g z i k (z : Coordinates n)
  rw [chartRicciTensor_def]
  apply Finset.sum_congr rfl
  intro j _
  rw [chartRiemannTensor_def]
  simp only [fun a b c d => partialDeriv_eqOn (coefficient_christoffel hg z a b c) d z.property,
    fun a b c => coefficient_christoffel hg z a b c z.property]

theorem IsCoefficientMetric.inverseOnE_eq (hg : IsCoefficientMetric G hsr g)
    (a : coordinateBall n s) (i j : ModelIndex n) :
    EqOn (chartInvGramOnE g a i j) (limitInverseEntry G i j) (ball 0 s) :=
  coefficient_inverseOnE hg a i j

theorem IsCoefficientMetric.christoffel_eq (hg : IsCoefficientMetric G hsr g)
    (a : coordinateBall n s) (i j k : ModelIndex n) :
    EqOn (chartChristoffel g a i j k) (limitConnection G i j k) (ball 0 s) :=
  coefficient_christoffel hg a i j k

end DifferentialGeometry.HarmonicRadius
