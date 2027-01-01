import RicciFlow.CheegerNaber2015.CodimensionTwo.LimitCoordinates.ComparisonLimit
import RicciFlow.CheegerNaber2015.HarmonicRadius.Compactness.Coefficients

/-! Stability of parameter distances under uniform convergence of positive coefficient forms. -/
noncomputable section
open Set Metric Filter Manifold
open scoped Topology ENNReal Manifold
namespace DifferentialGeometry.FourManifold
open HarmonicRadius DifferentialGeometry.Geometry

/-- Uniform operator-norm convergence of the coordinate coefficients, together with an eventual
common positive lower bound, implies convergence of all intrinsic parameter-ball distances. -/
theorem tendsto_quadraticLengthEDist_of_uniform_coefficients {n : ℕ} {s : ℝ} {J : Type*}
    {l : Filter J} [NeBot l] {P : J → coordinateBall n s → MetricCoefficients n}
    {G : coordinateBall n s → MetricCoefficients n} {m : ℝ} (hm : 0 < m)
    (h : ∀ δ > (0 : ℝ), ∀ᶠ i in l, ∀ z, ‖P i z - G z‖ ≤ δ)
    (hP : ∀ᶠ i in l, ∀ z (v : Coordinates n), m * ‖v‖ ^ 2 ≤ P i z v v)
    (z w : coordinateBall n s) :
    Tendsto (fun i => quadraticLengthEDist (𝓡 n) (fun u v => P i u v v) z w) l
      (𝓝 (quadraticLengthEDist (𝓡 n) (fun u v => G u v v) z w)) := by
  have hpt (x : coordinateBall n s) : Tendsto (fun i => P i x) l (𝓝 (G x)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [h (δ/2) (half_pos hδ)] with i hi
    rw [dist_eq_norm]
    exact (hi x).trans_lt (half_lt_self hδ)
  have hG (x : coordinateBall n s) (v : Coordinates n) : m * ‖v‖ ^ 2 ≤ G x v v := by
    apply ge_of_tendsto _ (hP.mono fun _ hi => hi x v)
    exact (((continuous_id (X := MetricCoefficients n)).clm_apply
      (continuous_const (y := v))).clm_apply (continuous_const (y := v))).continuousAt.tendsto.comp
        (hpt x)
  apply tendsto_quadraticLengthEDist_of_relative_bounds
  intro C hC
  have hc : 0 < C ^ 2 - 1 := by nlinarith
  filter_upwards [h ((C ^ 2 - 1)*m) (mul_pos hc hm),hP] with i hi hp
  change ∀ (x : coordinateBall n s) (v : Coordinates n),
    P i x v v ≤ C ^ 2 * G x v v ∧ G x v v ≤ C ^ 2 * P i x v v
  intro x v
  let A := P i x - G x
  have hd : ‖A v v‖ ≤ ((C ^ 2 - 1)*m) * ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖A v‖ * ‖v‖ := (A v).le_opNorm v
      _ ≤ (‖A‖ * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg v)
      _ = ‖A‖ * ‖v‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hi x) (sq_nonneg _)
  change |P i x v v - G x v v| ≤ _ at hd
  constructor
  · nlinarith only [(abs_le.mp hd).2,mul_le_mul_of_nonneg_left (hG x v) hc.le]
  · nlinarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_left (hp x v) hc.le]

end DifferentialGeometry.FourManifold
