import RicciFlow.CheegerNaber2015.FourManifold.RadialCharts.Native

/-! Identification of the limiting scalar trace with the native Laplace–Beltrami operator. -/
noncomputable section
open Manifold Set Metric Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Tensor.Coordinates
  Tensor0SBundle
variable {n : ℕ} {s r : ℝ} {G : C(coordinateBall n r, MetricCoefficients n)}
  {hsr : s ≤ r} {g : SmoothRiemannianMetric (𝓡 n) (coordinateBall n s)}
local notation "E" => Coordinates n

/-- In a coefficient metric the inverse Gram and Christoffel coefficients of the native
chart are the limiting parameter functions throughout the chart domain. -/
theorem IsCoefficientMetric.inverse_and_connection (hg : IsCoefficientMetric G hsr g)
    (p : coordinateBall n s) :
    (∀ i j, EqOn (chartInvGramOnE g p i j) (limitInverseEntry G i j) (ball 0 s)) ∧
    ∀ i j k, EqOn (chartChristoffel g p i j k) (limitConnection G i j k) (ball 0 s) := by
  have hcov (z : coordinateBall n s) : chartGramMatrix g p z = limitMatrix G z := by
    ext i j
    rw [chartGramMatrix_apply, chartBasisVecFiber_coordinateBall, chartBasisVecFiber_coordinateBall]
    exact (hg z (modelBasis n i) (modelBasis n j)).trans
      (parameterScalar_apply (fun w => G w (modelBasis n i) (modelBasis n j))
        ⟨z,ball_subset_ball hsr z.property⟩).symm
  have hQ i j : EqOn (chartGramOnE g p i j) (limitEntry G i j) (ball 0 s) := by
    intro x hx
    let z : coordinateBall n s := ⟨x,hx⟩
    rw [chartGramOnE_def, show (extChartAt (𝓡 n) p).symm x = z from
      extChartAt_opens_symm_apply _ p z, hcov]
    rfl
  have hA i j : EqOn (chartInvGramOnE g p i j) (limitInverseEntry G i j) (ball 0 s) := by
    intro x hx
    let z : coordinateBall n s := ⟨x,hx⟩
    change chartInvGramMatrix g p ((extChartAt (𝓡 n) p).symm x) i j = _
    rw [show (extChartAt (𝓡 n) p).symm x = z from extChartAt_opens_symm_apply _ p z]
    simp only [chartInvGramMatrix,hcov]
    rfl
  refine ⟨hA,?_⟩
  intro i j k x hx
  rw [chartChristoffel_def]
  unfold limitConnection parameterChristoffel
  apply congrArg ((1 / 2 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [show chartInvGramMatrix g p ((extChartAt (𝓡 n) p).symm x) k l = _ from hA k l hx,
    partialDeriv_eqOn (hQ l j) i hx, partialDeriv_eqOn (hQ l i) j hx,
    partialDeriv_eqOn (hQ i j) l hx]

/-- Smooth functions on the actual coefficient manifold have native scalar Laplacian
given by the limiting harmonic-coordinate trace. -/
theorem IsCoefficientMetric.laplacian_eq_limitTestLaplacian
    (hg : IsCoefficientMetric G hsr g)
    (hΓ : ∀ x ∈ ball 0 s, ∀ k : ModelIndex n,
      ∑ i, ∑ j, limitInverseEntry G i j x * limitConnection G i j k x = 0)
    (z : coordinateBall n s) {f : coordinateBall n s → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) :
    laplacian (LeviCivita g) g f z = limitTestLaplacian G (parameterScalar f) z := by
  obtain ⟨hA,hC⟩ := hg.inverse_and_connection z
  let A (i j) := limitInverseEntry G i j (z : E)
  let C (i j k) := limitConnection G i j k (z : E)
  let d i := partialDeriv i (scalarOnE (I := 𝓡 n) z f) (z : E)
  have hcancel : ∑ i, ∑ j, A i j * (∑ k, C i j k * d k) = 0 := by
    simp only [Finset.mul_sum, ← mul_assoc]
    conv_lhs => enter [2,i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    simp only [← Finset.sum_mul]
    exact (congrArg (· * d k) (hΓ z z.property k)).trans (zero_mul _)
  have ha i j : chartInvGramMatrix g z z i j = A i j := by
    have h₁ := hA i j z.property
    change chartInvGramMatrix g z ((extChartAt (𝓡 n) z).symm (z : E)) i j = _ at h₁
    rwa [extChartAt_opens_symm_apply _ z z] at h₁
  have hz : extChartAt (𝓡 n) z z = (z : E) := rfl
  rw [laplacian_eq_chart_hessian_trace g z hf (mem_chart_source _ _)]
  simp only [ha, chartHessianTensor_def, chartIteratedPartialDeriv_def, hz, mul_sub,
    Finset.sum_sub_distrib]
  have hi i j k : chartChristoffel g z i j k (z : E) = C i j k := hC i j k z.property
  simp only [hi]
  change _ - (∑ i, ∑ j, A i j * (∑ k, C i j k * d k)) = _
  rw [hcancel, sub_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [partialDeriv_eqOn (partialDeriv_eqOn (scalarOnE_eq_parameterScalar z f) j) i z.property]

end DifferentialGeometry.HarmonicRadius
