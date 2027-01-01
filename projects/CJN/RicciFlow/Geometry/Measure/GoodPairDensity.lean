/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Comparison.MovingBallAverages

/-! Relative Bishop--Gromov comparison turns a small discarded pair-volume
into density near every pair of points in the inner half ball. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Geometry
open DifferentialGeometry Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure

/-- A relative volume threshold ensuring that good endpoint pairs meet
all products of small balls in the inner half ball. -/
def goodPairDensityThreshold (n : ℕ) (a η : ℝ) : ℝ :=
  1 / (2 * (Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (2 / η) ^ n) ^ 2)

theorem goodPairDensityThreshold_pos (n : ℕ) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    0 < goodPairDensityThreshold n a η := by
  unfold goodPairDensityThreshold
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Small discarded product volume implies actual endpoint-pair density.
The estimate uses relative Bishop--Gromov comparison, with no absolute
noncollapse assumption and no regularity hypothesis on the good set. -/
theorem exists_nearby_good_pair_of_volume
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (p : M) {q r a η : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hscale : q * r ≤ a) (hη : 0 < η) (hηhalf : η ≤ 1 / 2)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {P : Set (M × M)}
    (hsmall : ((riemannianVolumeMeasure I M g).prod (riemannianVolumeMeasure I M g))
      ((riemannianBallOf g p r ×ˢ riemannianBallOf g p r) \ P) ≤
        ENNReal.ofReal (goodPairDensityThreshold (Module.finrank ℝ E) a η) *
          (riemannianVolumeMeasure I M g (riemannianBallOf g p r)) ^ 2)
    {x y : M} (hx : x ∈ riemannianBallOf g p (r / 2))
    (hy : y ∈ riemannianBallOf g p (r / 2)) :
    ∃ x' ∈ riemannianBallOf g x (η * r),
      ∃ y' ∈ riemannianBallOf g y (η * r), (x', y') ∈ P := by
  let μ := riemannianVolumeMeasure I M g
  let : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite g
  let A := riemannianBallOf g p r
  let Bx := riemannianBallOf g x (η * r)
  let By := riemannianBallOf g y (η * r)
  let n := Module.finrank ℝ E
  let D := Real.exp (2 * a * ((n - 1 : ℕ) : ℝ)) * (2 / η) ^ n
  have hD : 0 < D := by dsimp [D]; positivity
  have hcoef := goodPairDensityThreshold_pos n a hη
  have hsub {z : M} (hz : z ∈ riemannianBallOf g p (r / 2)) :
      riemannianBallOf g z (η * r) ⊆ A := by
    intro w hw
    have ht := (riemannianEDistOf_triangle g p z w).trans_lt (ENNReal.add_lt_add hz hw)
    have ht' : riemannianEDistOf g p w < ENNReal.ofReal (r / 2 + η * r) := by
      simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ r / 2)
        (by positivity : 0 ≤ η * r)] using ht
    exact ht'.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))
  have hmass {z : M} (hz : z ∈ riemannianBallOf g p (r / 2)) :
      μ A ≤ ENNReal.ofReal D * μ (riemannianBallOf g z (η * r)) := by
    have hdist : riemannianEDistOf g z p ≤ ENNReal.ofReal r := by
      rw [riemannianEDistOf_comm]
      exact hz.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hm := moving_ball_volume_le_scaledRicci_power g hg hq hRic z p
      (d := r) (r := η * r) (R := r) hr.le (mul_pos hη hr) hr.le hdist (by nlinarith)
    apply hm.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    have hN : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    have hN0 : 0 ≤ (n : ℝ) - 1 := by rw [← hN]; positivity
    have he : q * ((n : ℝ) - 1) * (r + r) ≤ 2 * a * ((n - 1 : ℕ) : ℝ) := by
      rw [hN]
      nlinarith [mul_le_mul_of_nonneg_right hscale hN0]
    have hratio : (r + r) / (η * r) = 2 / η := by field_simp; ring
    rw [hratio]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (by positivity)
  have hBx := riemannianBall_volume_ne_zero_ne_top g hg x (mul_pos hη hr)
  have hBy := riemannianBall_volume_ne_zero_ne_top g hg y (mul_pos hη hr)
  have hproduct0 : 0 < μ Bx * μ By := ENNReal.mul_pos_iff.mpr
    ⟨pos_iff_ne_zero.mpr hBx.1, pos_iff_ne_zero.mpr hBy.1⟩
  have hproductfin : μ Bx * μ By ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top hBx.2 hBy.2
  have hsmall' : μ.prod μ ((A ×ˢ A) \ P) < μ Bx * μ By := by
    apply hsmall.trans_lt
    have hbound : (μ A) ^ 2 ≤ ENNReal.ofReal D ^ 2 * (μ Bx * μ By) := by
      have hm := mul_le_mul' (hmass hx) (hmass hy)
      simpa only [pow_two, mul_mul_mul_comm] using hm
    have hcancel : ENNReal.ofReal (goodPairDensityThreshold n a η) * ENNReal.ofReal D ^ 2 =
        (1 / 2 : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_pow hD.le, ← ENNReal.ofReal_mul hcoef.le]
      change ENNReal.ofReal (1 / (2 * D ^ 2) * D ^ 2) = _
      have he : 1 / (2 * D ^ 2) * D ^ 2 = (1 / 2 : ℝ) := by field_simp
      rw [he, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    calc
      _ ≤ ENNReal.ofReal (goodPairDensityThreshold n a η) *
          (ENNReal.ofReal D ^ 2 * (μ Bx * μ By)) := mul_le_mul' le_rfl hbound
      _ = (1 / 2 : ℝ≥0∞) * (μ Bx * μ By) := by rw [← mul_assoc, hcancel]
      _ < _ := by
        simpa only [one_mul] using ENNReal.mul_lt_mul_left hproduct0.ne' hproductfin
          (by norm_num : (1 / 2 : ℝ≥0∞) < 1)
  by_contra hnone
  have hbox : Bx ×ˢ By ⊆ (A ×ˢ A) \ P := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    refine ⟨⟨hsub hx hz, hsub hy hw⟩, ?_⟩
    intro hP
    exact hnone ⟨z, hz, w, hw, hP⟩
  have hm := measure_mono (μ := μ.prod μ) hbox
  rw [Measure.prod_prod] at hm
  exact (not_lt_of_ge hm) hsmall'

end RicciFlow.Geometry
