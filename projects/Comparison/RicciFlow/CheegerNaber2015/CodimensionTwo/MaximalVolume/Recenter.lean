import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.LocalBallRatio
import RicciFlow.CheegerNaber2015.CodimensionTwo.Growth.SmallBallDensity

/-! Sharp asymptotic volume growth at one point forces maximal balls at all centers. -/
noncomputable section
open Set Bundle Manifold Filter MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A sharp lower volume coefficient valid at large radii is valid on every ball at every
center on a complete Ricci-nonnegative manifold, with no loss in the coefficient. -/
theorem volume_lower_at_all_centers_of_eventually_volume_growth (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) (hRic : RicciBoundedBelow g 0) (p : M) {c : ℝ}
    (hV : ∀ᶠ R : ℝ in atTop, ENNReal.ofReal (c * R ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g p R))
    (x : M) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (c * r ^ Module.finrank ℝ E) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
  let D := (riemannianEDistOf g x p).toReal
  have hD : 0 ≤ D := ENNReal.toReal_nonneg
  have hd : ENNReal.ofReal D = riemannianEDistOf g x p :=
    ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g x p)
  have hsmall : Tendsto (fun R : ℝ => D / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hratio : Tendsto (fun R : ℝ => R / (R + D)) atTop (𝓝 1) := by
    have h := ((hsmall.const_add 1).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0))
    simp only [add_zero, inv_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [hR.ne']
  let n := Module.finrank ℝ E
  have hlim := (hratio.pow n).const_mul (c * r ^ n)
  simp only [one_pow, mul_one] at hlim
  apply le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hlim)
  filter_upwards [hV, eventually_gt_atTop r] with R hVR hrR
  have hR := hr.trans hrR
  have hS : riemannianBallOf g p R ⊆ riemannianBallOf g x (R + D) := by
    intro y hy
    change riemannianEDistOf g p y < ENNReal.ofReal R at hy
    change riemannianEDistOf g x y < ENNReal.ofReal (R + D)
    rw [add_comm R D, ENNReal.ofReal_add hD hR.le, hd]
    exact (riemannianEDistOf_triangle g x p y).trans_lt
      (ENNReal.add_lt_add_left (riemannianEDistOf_ne_top g x p) hy)
  have hB := riemannianBallOf_volume_ratio_ge_of_ricci_nonneg g hg x hr
    (show r ≤ R + D by linarith) (fun z _ v => by simpa using hRic z v)
  have h := (mul_le_mul' (le_refl (ENNReal.ofReal ((r / (R + D)) ^ n)))
    (hVR.trans (measure_mono hS))).trans hB
  rw [← ENNReal.ofReal_mul (by positivity)] at h
  change ENNReal.ofReal (c * r ^ n * (R / (R + D)) ^ n) ≤ _
  have he : c * r ^ n * (R / (R + D)) ^ n = (r / (R + D)) ^ n * (c * R ^ n) := by
    rw [div_pow, div_pow]; ring
  rw [he]; exact h

end DifferentialGeometry
