import RicciFlow.CheegerNaber2015.VolumeScales.GeometryBound
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.ModelCurvatureLimit

/-! Sharp normalized-volume bounds uniform over all subunit observation radii. -/
noncomputable section
open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A unit ball almost attaining its Euclidean volume forces the normalized
volumes of all concentric subunit balls to lie in the same sharp interval. -/
theorem normalized_volume_bounds_of_unit_ball (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ)))
    (p : M) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    let n := Module.finrank ℝ E
    let μ := riemannianVolumeMeasure I M g
    let C := Real.exp (Real.sqrt κ * (n - 1 : ℕ))
    μ.real (riemannianBallOf g p 1) / C ≤ μ.real (riemannianBallOf g p r) / r ^ n ∧
      μ.real (riemannianBallOf g p r) / r ^ n ≤ euclideanUnitBallVolume n * C := by
  let n := Module.finrank ℝ E
  let unitVol := euclideanUnitBallVolume n
  let V (s : ℝ) := (riemannianVolumeMeasure I M g).real (riemannianBallOf g p s)
  let B := modelVolume (-κ) n
  let C := Real.exp (Real.sqrt κ * (n - 1 : ℕ))
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hω : 0 < unitVol := euclideanUnitBallVolume_pos _
  have hC : 0 < C := Real.exp_pos _
  have hB {s : ℝ} (hs : 0 < s) : 0 < B s := modelVolume_pos hn hs
    ⟨hs.le, fun h => (not_lt_of_ge (neg_nonpos.mpr hκ) h).elim⟩
  have hlarge := riemannianBallOf_volume_model_comparison g hg (-κ) hRic p hr hr₁
    (fun h => (not_lt_of_ge (neg_nonpos.mpr hκ) h).elim)
  have hsmall := riemannianBallOf_volume_model_comparison g hg (-κ) hRic p hr le_rfl
    (fun h => (not_lt_of_ge (neg_nonpos.mpr hκ) h).elim)
  have hrel := ENNReal.toReal_mono
    (ENNReal.div_ne_top (hsmall.2.trans_lt ENNReal.ofReal_lt_top).ne
      (ENNReal.ofReal_pos.mpr (hB hr)).ne') hlarge.1
  rw [ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal (hB hr).le,
    ENNReal.toReal_ofReal (hB zero_lt_one).le] at hrel
  change V 1 / B 1 ≤ V r / B r at hrel
  have hrel' := (div_le_div_iff₀ (hB zero_lt_one) (hB hr)).mp hrel
  have habs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsmall.2
  rw [ENNReal.toReal_ofReal (hB hr).le] at habs
  change V r ≤ B r at habs
  have heu : unitVol * r ^ n ≤ B r := by
    rw [← modelVolume_zero n r hn]
    rw [modelVolume_eq_hypRadVol_of_nonpos 0 n r le_rfl]
    dsimp [B]
    rw [modelVolume_eq_hypRadVol_of_nonpos (-κ) n r (neg_nonpos.mpr hκ)]
    simp only [neg_zero, Real.sqrt_zero, neg_neg]
    exact mul_le_mul_of_nonneg_left
      (hyperbolicRadialVolume_euclidean_bounds (n - 1) (Real.sqrt_nonneg κ) hr.le).1
      (mul_nonneg (Nat.cast_nonneg _) hω.le)
  have hub {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) : B s ≤ unitVol * s ^ n * C := by
    have hh := modelVolume_neg_le_euclidean_mul_exp n hκ le_rfl hs.le
    rw [modelVolume_zero n s hn] at hh
    apply hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg hω.le (pow_nonneg hs.le _)))
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hs₁
  have hb₁ : B 1 ≤ unitVol * C := by simpa only [one_pow, mul_one] using hub zero_lt_one le_rfl
  change V 1 / C ≤ V r / r ^ n ∧ V r / r ^ n ≤ unitVol * C
  constructor
  · apply (div_le_div_iff₀ hC (pow_pos hr _)).mpr
    apply le_of_mul_le_mul_left (a := unitVol) _ hω
    calc
      _ = V 1 * (unitVol * r ^ n) := by ring
      _ ≤ V 1 * B r := mul_le_mul_of_nonneg_left heu measureReal_nonneg
      _ ≤ V r * B 1 := hrel'
      _ ≤ V r * (unitVol * C) := mul_le_mul_of_nonneg_left hb₁ measureReal_nonneg
      _ = _ := by ring
  · apply (div_le_iff₀ (pow_pos hr _)).mpr
    exact (habs.trans (hub hr hr₁)).trans_eq (by ring)

end DifferentialGeometry
