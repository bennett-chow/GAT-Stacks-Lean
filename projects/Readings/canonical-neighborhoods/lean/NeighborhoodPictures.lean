import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.HighCurvatureModelBounds

open DifferentialGeometry.PDE.RicciFlow.Perelman
open CanonicalNeighborhood.FiniteHorn

namespace RicciFlow.NeighborhoodPictures

/-- A radius that works uniformly for the flows in ModelRadiusWorksClosed. -/
theorem model_at_high_curvature {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    (he : 0 < eps) (he1 : eps < 1) (hk : 0 < kappa) (hs : 0 < sigma)
    (hp : AdmissiblePinchingFunction Phi) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.sqrt eps ∧ ModelRadiusWorksClosed eps kappa sigma Phi r := by
  exact abstract_model_theorem he he1 hk hs hp

/-- Uniform bounds on the coefficient over every spherical latitude. -/
theorem latitude_bounds {C k m : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hm : -1 ≤ m) (hm' : m ≤ 1) :
    C / (1 + k) ≤ C / (1 + (1 - m ^ 2) * k) ∧
      C / (1 + (1 - m ^ 2) * k) ≤ C := by
  have hplus : 0 ≤ 1 + m := by linarith
  have hminus : 0 ≤ 1 - m := by linarith
  have hlat : 0 ≤ 1 - m ^ 2 := by nlinarith [mul_nonneg hplus hminus]
  have hd : 0 < 1 + (1 - m ^ 2) * k := by positivity
  constructor
  · apply div_le_div_of_nonneg_left hC hd
    nlinarith [mul_nonneg (sq_nonneg m) hk]
  · apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hC (mul_nonneg hlat hk)]

end RicciFlow.NeighborhoodPictures

#print axioms RicciFlow.NeighborhoodPictures.model_at_high_curvature
#print axioms RicciFlow.NeighborhoodPictures.latitude_bounds
