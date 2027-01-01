import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.CoefficientDistances
import DifferentialGeometry.Geometry.Measure.Area.ManifoldEuclidean
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-! Separation of parameter points by the elliptic limiting length distance. -/
noncomputable section
open Manifold Metric Set
open scoped Manifold ContDiff ENNReal InnerProductSpace
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry

/-- The lower ellipticity bound on a continuous metric form prevents its intrinsic distance
from identifying distinct coordinate points. The inequality holds up to the whole open ball. -/
theorem edist_le_inv_mul_coefficientEDist {n : ℕ} {r s m : ℝ} (hsr : s ≤ r)
    (G : C(coordinateBall n r, MetricCoefficients n)) (hm : 0 < m)
    (h : ∀ z (v : Coordinates n), m ^ 2 * ‖v‖ ^ 2 ≤ G z v v) (z w : coordinateBall n s) :
    edist (z : Coordinates n) (w : Coordinates n) ≤
      ENNReal.ofReal m⁻¹ * coefficientEDist G hsr z w := by
  let g₀ := standardEuclideanMetric (Coordinates n)
  let S := coordinateBall n s
  let H := g₀.restrictOpen S
  have he (a : S) (v : TangentSpace (𝓡 n) a) : H.inner a v v = ‖(v : Coordinates n)‖ ^ 2 := by
    exact @real_inner_self_eq_norm_sq (Coordinates n) _ _ v
  calc
    _ = riemannianEDistOf g₀ z.val w.val := (riemannianEDistOf_standardEuclideanMetric _ _).symm
    _ ≤ riemannianEDistOf H z w := riemannianEDistOf_le_restrictOpen g₀ S z w
    _ = quadraticLengthEDist (𝓡 n) (fun a v => H.inner a v v) z w :=
      (quadraticLengthEDist_inner _ H z w).symm
    _ ≤ _ := by
      apply quadraticLengthEDist_le_mul_of_le (𝓡 n) (inv_pos.mpr hm)
      intro a v
      rw [he, inv_pow, ← div_eq_inv_mul]
      apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
      rw [mul_comm]
      exact h _ _

end DifferentialGeometry.HarmonicRadius
