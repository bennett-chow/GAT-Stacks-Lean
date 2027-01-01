import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.ShellMarks.ScaledJets
import RicciFlow.CheegerNaber2015.RegularConvergence.ChartJets

/-! Intrinsic value, gradient and Hessian controls on the original harmonic body charts. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius PoissonHessian Geometry.Curvature
  Geometry.Connection Geometry.Operator Tensor0SBundle
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Convert true first and second Cartesian derivatives of a smooth scalar into the
two invariant norms used in the compact sublevel catalogue. -/
theorem intrinsic_body_mark_jet_bounds {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric (𝓡 n) M} {m L r : ℝ} {o : M}
    {φ : OpenPartialHomeomorph (Euc n) M} (h : IsEllipticChart g m L o r φ)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f) {z : Euc n} (hz : z ∈ ball 0 r)
    {B C : ℝ} (hB : ‖fderiv ℝ (f ∘ φ) z‖ ≤ B) (hC : ‖fderiv ℝ (fderiv ℝ (f ∘ φ)) z‖ ≤ C) :
    Real.sqrt (normGradSqFun g f (φ z)) ≤ B / m ∧
      Real.sqrt (normSq0S g (φ z) 2 (hessTensorAt g f (φ z))) ≤
        (n : ℝ)^2 * coordinateInverseBound n m *
          ((n : ℝ)^2 * (C * modelBasisBound n^2) + chartHessianDrift n m r * B) := by
  refine ⟨(h.sqrt_normGradSq_le_chart hf ⟨z,hz⟩).trans
    (div_le_div_of_nonneg_right hB h.ellipticity.lower_pos.le),?_⟩
  apply (intrinsic_hessian_le_coordinate_sum h hf.contMDiffOn ⟨z,hz⟩).trans
  have hi (i j : ModelIndex n) : |secondEntry (f ∘ φ) i j z| ≤ C * modelBasisBound n^2 :=
    (abs_bilinear_entry_le (fderiv ℝ (fderiv ℝ (f ∘ φ)) z) i j).trans
      (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (coordinateInverseBound_nonneg n m))
  refine add_le_add ?_
    (mul_le_mul_of_nonneg_left hB (chartHessianDrift_nonneg n m h.chart.radius_pos))
  calc
    _ ≤ ∑ _ : ModelIndex n, ∑ _ : ModelIndex n, C * modelBasisBound n^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hi i j
    _ = _ := by simp [ModelIndex,Coordinates]; ring

end DifferentialGeometry.FourManifold
