import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound
import DifferentialGeometry.Geometry.Measure.BallComparison

/-! Uniform volume growth about moving centers before and after the blowup (5.6). -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry
open Geometry.Riemannian Integral.Measure Geometry.Riemannian.VolumeComparison
  Geometry.Riemannian.BonnetMyers

/-- Explicit dimension-only constant in the moving-center volume lower bound. -/
def movingCenterVolumeConstant (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-2 * (n - 1 : ℕ)) / 4 ^ n)

theorem movingCenterVolumeConstant_pos (n : ℕ) : 0 < movingCenterVolumeConstant n :=
  ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) (by positivity))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Unit-ball noncollapse at p and Ric≥−(n−1) give Euclidean-order lower
growth on every ball of radius at most two around any x in B₁(p). -/
theorem volume_ball_lower_of_moving_center (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (p : M) {v : ℝ≥0∞}
    (hv : v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p 1))
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) {x : M}
    (hx : x ∈ riemannianBallOf g p 1) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    movingCenterVolumeConstant (Module.finrank ℝ E) * v * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  let n := Module.finrank ℝ E
  have hsub : riemannianBallOf g p 1 ⊆ riemannianBallOf g x 2 := by
    intro y hy
    change riemannianEDistOf g p x < ENNReal.ofReal 1 at hx
    change riemannianEDistOf g p y < ENNReal.ofReal 1 at hy
    change riemannianEDistOf g x y < ENNReal.ofReal 2
    rw [riemannianEDistOf_comm] at hx
    exact (riemannianEDistOf_triangle g x p y).trans_lt
      ((ENNReal.add_lt_add hx hy).trans_eq (by norm_num))
  have hratio := riemannianBallOf_volume_ratio_ge_of_ricci_lower g hg x
    (by norm_num : (0 : ℝ) ≤ 1) hr hr2 (fun y _ z => by simpa using hRic y z)
  have he :
      Real.exp (-(1 * ((n - 1 : ℕ) : ℝ) * 2)) * (r / (2 * 2)) ^ n =
        (Real.exp (-2 * (n - 1 : ℕ)) / 4 ^ n) * r ^ n := by
    rw [one_mul, show -(↑(n - 1) * 2 : ℝ) = -2 * (n - 1 : ℕ) by ring, div_pow]
    ring
  change _ ≤ riemannianVolumeMeasure I M g (riemannianBallOf g x r) at hratio
  change ENNReal.ofReal (Real.exp (-(1 * ((n - 1 : ℕ) : ℝ) * 2)) * (r / (2 * 2)) ^ n) *
    riemannianVolumeMeasure I M g (riemannianBallOf g x 2) ≤ _ at hratio
  rw [he, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le] at hratio
  calc
    _ = (movingCenterVolumeConstant n * ENNReal.ofReal r ^ n) * v := by ac_rfl
    _ ≤ _ := (mul_le_mul' le_rfl (hv.trans (measure_mono hsub))).trans hratio

/-- After rescaling distances by t⁻¹, the moving-center bound survives
unaltered out to radius 2/t. Thus the permitted radii exhaust every fixed
bounded interval in a blowup with t tending to zero. -/
theorem rescaled_volume_ball_lower_of_moving_center (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (p : M) {v : ℝ≥0∞}
    (hv : v ≤ riemannianVolumeMeasure I M g (riemannianBallOf g p 1))
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E - 1 : ℕ) : ℝ))) {x : M}
    (hx : x ∈ riemannianBallOf g p 1) {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (htR : t * R ≤ 2) :
    let g' := scaleMetric (t⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr ht)) g
    movingCenterVolumeConstant (Module.finrank ℝ E) * v * ENNReal.ofReal R ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure I M g' (riemannianBallOf g' x R) := by
  have h := (Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff g (t⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr ht)) x (t * R) _).mpr
    (volume_ball_lower_of_moving_center g hg p hv hRic hx (mul_pos ht hR) htR)
  rwa [Real.sqrt_sq (inv_nonneg.mpr ht.le), inv_mul_cancel_left₀ ht.ne'] at h

end DifferentialGeometry
