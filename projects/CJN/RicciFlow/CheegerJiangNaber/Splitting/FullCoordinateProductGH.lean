/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerJiangNaber.Splitting.OriginalVectorProductCoverage
import RicciFlow.CheegerJiangNaber.Splitting.FullProductParameters
import RicciFlow.Topology.MetricSpace.MetricFactorProductGH
import RicciFlow.Topology.MetricSpace.GeodesicBallCenters
import RicciFlow.Geometry.Metric.ProperGeodesic
import RicciFlow.CheegerNaber2015.Stratification.ModelClosure

/-!
Actual full-rank compact product models at the original center with explicit error bounds.
-/

noncomputable section
namespace CheegerJiangNaber
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open Geometry.Riemannian Geometry.Operator Geometry.Connection Integral.Measure
open Bundle Manifold Set Filter _root_.MeasureTheory WithLp
open scoped Manifold ContDiff ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem abs_sub_le_sqrt_mul_of_sq_bound {a b C r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h : |a ^ 2 - b ^ 2| ≤ C * r ^ 2) : |a - b| ≤ Real.sqrt C * r := by
  have hd : (a - b) ^ 2 ≤ |a ^ 2 - b ^ 2| := by
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (by nlinarith : a ^ 2 - b ^ 2 ≤ 0)]
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr hab)]
    · rw [abs_of_nonneg (by nlinarith : 0 ≤ a ^ 2 - b ^ 2)]
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr hba)]
  have hs : (Real.sqrt C * r) ^ 2 = C * r ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]
  have hn := mul_nonneg (Real.sqrt_nonneg C) hr
  nlinarith only [hd, h, hs, hn, sq_abs (a - b), abs_nonneg (a - b)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual full-rank compact product balls approximate the original
centered ball. All numerical buffers and errors precede the geometry;
the compact transverse factor is constructed from returned coordinate
images. This does not assert cone structure or the source neck good set. -/
theorem IsHarmonicSplittingOnBall.exists_full_coordinate_product_gh
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} [NeZero k]
    {q r a η ε β ζ ρ w : ℝ} (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ)
    (hρ : 0 < ρ) (hw : 0 < w) (hwsmall : w ≤ 1 / (4096 * ((k : ℝ) + 1) ^ 2))
    (hρsmall : ρ ≤ w / 64)
    (hβsmall : 3 * β < 1 / (Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (2 / ρ) ^ Module.finrank ℝ E))
    (herror : Real.sqrt (fullCoordinateSquaredError k η ε ζ ρ) + 2 * ρ ≤ w / 64)
    (hbuffer : w / 64 + fullCoordinateCoverageError k η ε ζ ρ + ρ +
      Real.sqrt (fullCoordinateSquaredError k η ε ζ ρ) ≤ w / 8)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < commonCoordinateGoodSetTolerance (Module.finrank ℝ E) k a η ε β ζ) :
    letI : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
    let Y := riemannianClosedBallOf g o (r / 4)
    ∃ hY : IsCompact Y,
      letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
      ∃ p ∈ riemannianBallOf g o (ρ * r), ∃ Z : Set Y, ∃ hZ : IsCompact Z,
        letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
        ∃ z₀ : Z, Metric.ghDistClosedBalls o (toLp 2 (coordinateValue u p, z₀))
          ⟨w * r / 64, by nlinarith [h.radius_pos]⟩ ≤
            (2 * fullCoordinateCoverageError k η ε ζ ρ +
              9 * Real.sqrt (fullCoordinateSquaredError k η ε ζ ρ) / 2 + 12 * ρ) * r := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  have hδ : δ ≤ 1 := hsmall.le.trans (min_le_left _ _)
  let : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
  have hwm : w ≤ 1 / 4096 := hwsmall.trans (one_div_le_one_div_of_le (by norm_num) (by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]))
  have hwb : w ≤ 1 / (128 * ((k : ℝ) + 1)) := hwsmall.trans
    (one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
  have hρw : ρ ≤ w := by linarith
  have hρcov := hρw.trans hwsmall
  obtain ⟨G, hG, _hGmeas, hbad, _hne, P, hreturn, hQ, hlevel, hprod⟩ :=
    h.exists_original_coordinate_projection hEnorm hn hq hscale hη hηhalf hε hβ hζ hρ
      hβsmall hRic (hρw.trans hwb) hsmall
  let projG := RicciFlow.Geometry.coordinateCorrection P (coordinateValue u) (coordinateValue u o)
  let Y := riemannianClosedBallOf g o (r / 4)
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hY : IsCompact Y := hg.closedEBall_isCompact o (r / 4)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let projAll : G → Y := fun x => ⟨(projG x).val, by
    change riemannianEDistOf g o (projG x).val ≤ ENNReal.ofReal (r / 4)
    exact (hG (projG x).property).le⟩
  let A := G ∩ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1)))
  let A₀ := G ∩ riemannianBallOf g o (w * r)
  let lift : A → G := fun x => ⟨x.val, x.property.1⟩
  let proj : A → Y := fun x => projAll (lift x)
  have hA₀ : A₀ ⊆ A := by
    intro x hx
    refine ⟨hx.1, riemannianBallOf_mono g o ?_ hx.2⟩
    exact (mul_le_mul_of_nonneg_right hwb hr.le).trans_eq (by ring)
  let C := fullCoordinateSquaredError k η ε ζ ρ
  let d := Real.sqrt C
  let e := fullCoordinateCoverageError k η ε ζ ρ
  have hC : 0 ≤ C := by dsimp only [C, fullCoordinateSquaredError]; positivity
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have he : 0 ≤ e := by dsimp only [e, fullCoordinateCoverageError]; positivity
  let μ := riemannianVolumeMeasure I M g
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (2 / ρ) ^ Module.finrank ℝ E
  have hD : 0 < D := by positivity
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hbadStrict : μ (riemannianBallOf g o (r / 4) \ G) <
      μ (riemannianBallOf g o r) / ENNReal.ofReal D := by
    apply hbad.trans_lt
    have hc : ENNReal.ofReal (3 * β) < ENNReal.ofReal (1 / D) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hβsmall
    have hh := ENNReal.mul_lt_mul_left hmass.1 hmass.2 hc
    rw [ENNReal.ofReal_div_of_pos hD, ENNReal.ofReal_one] at hh
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
  have hedist (x y : M) : riemannianEDistOf g x y = edist x y := by
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I)]
  have hdist {z : M} {R : ℝ} (hz : z ∈ riemannianBallOf g o R) : dist o z < R := by
    change riemannianEDistOf g o z < ENNReal.ofReal R at hz
    rwa [hedist, edist_lt_ofReal] at hz
  have hmem {z : M} {R : ℝ} (hz : dist o z < R) : z ∈ riemannianBallOf g o R := by
    change riemannianEDistOf g o z < ENNReal.ofReal R
    rwa [hedist, edist_lt_ofReal]
  have ho : o ∈ riemannianBallOf g o r := hmem (by simpa using hr)
  have hdense (y : M) (hy : y ∈ riemannianBallOf g o r)
      (hbuf : dist o y + ρ * r ≤ r / 4) :
      ∃ z ∈ G ∩ riemannianBallOf g o (r / 4), dist y z < ρ * r :=
    RicciFlow.Geometry.exists_nearby_mem_of_ricci_bad_mass g hEnorm o hq hr hscale hρ
      (by linarith) hRic hbadStrict hy hbuf
  have hwr : w * r ≤ r / 4096 := by nlinarith only [mul_le_mul_of_nonneg_right hwm hr.le]
  have hρr : ρ * r ≤ w * r / 64 := by nlinarith only [mul_le_mul_of_nonneg_right hρsmall hr.le]
  have hwrPos : 0 < w * r := mul_pos hw hr
  obtain ⟨p, hp, hpo⟩ := hdense o ho (by
    simp only [dist_self, zero_add]
    linarith only [hρr, hwr, hr])
  have hp₀ : p ∈ A₀ := ⟨hp.1, hmem (by linarith only [hpo, hρr, hwrPos])⟩
  have hnear : ∀ x ∈ Metric.closedBall p (w * r / 8), ∃ z ∈ A₀, dist x z ≤ ρ * r := by
    intro x hx
    have hxp : dist p x ≤ w * r / 8 := by simpa only [Metric.mem_closedBall, dist_comm] using hx
    have hxo : dist o x < ρ * r + w * r / 8 :=
      (dist_triangle o p x).trans_lt (add_lt_add_of_lt_of_le hpo hxp)
    obtain ⟨z, hz, hdz⟩ := hdense x (hmem (by linarith only [hxo, hρr, hwr, hr]))
      (by linarith only [hxo, hρr, hwr, hr])
    refine ⟨z, ⟨hz.1, hmem ?_⟩, hdz.le⟩
    have hh := dist_triangle o x z
    linarith only [hh, hxo, hdz, hρr, hwrPos]
  have hinside : A ∩ Metric.closedBall p (w * r / 8) ⊆ A₀ := by
    intro x hx
    refine ⟨hx.1.1, hmem ?_⟩
    have hxp : dist p x ≤ w * r / 8 := by simpa only [Metric.mem_closedBall, dist_comm] using hx.2
    have hh := dist_triangle o p x
    linarith only [hh, hpo, hxp, hρr, hwrPos]
  have hbase : dist (coordinateValue u p) (coordinateValue u o) + w * r / 64 ≤ w * r := by
    have hh := h.dist_coordinateValue_le_compatible hEnorm hδ
      (riemannianBallOf_mono g o (by linarith) hp.2)
      (riemannianBallOf_mono g o (by linarith) ho)
    simp only [one_add_one_eq_two, dist_comm p o] at hh
    linarith only [hh, hpo, hρr, hwrPos]
  have hmetric (x y : A) :
      |dist (toLp 2 (coordinateValue u x.val, proj x))
        (toLp 2 (coordinateValue u y.val, proj y)) - dist x.val y.val| ≤ d * r := by
    apply abs_sub_le_sqrt_mul_of_sq_bound dist_nonneg dist_nonneg hC hr.le
    have hh := hprod (lift x) (lift y) x.property.2 y.property.2
    change |dist (toLp 2 (coordinateValue u x.val, proj x))
      (toLp 2 (coordinateValue u y.val, proj y)) ^ 2 - dist x.val y.val ^ 2| ≤ C * r ^ 2
    rw [prod_dist_sq_eq_of_L2]
    simp only [toLp_fst, toLp_snd, dist_eq_norm]
    change |‖coordinateValue u x.val - coordinateValue u y.val‖ ^ 2 +
      dist (projG (lift x)).val (projG (lift y)).val ^ 2 - dist x.val y.val ^ 2| ≤ C * r ^ 2
    change |dist (projG (lift x)).val (projG (lift y)).val ^ 2 +
      ‖coordinateValue u x.val - coordinateValue u y.val‖ ^ 2 -
        dist x.val y.val ^ 2| ≤ C * r ^ 2 at hh
    convert hh using 1
    congr 1
    ring
  have hcover (x : A) (hx : x.val ∈ A₀) (v : EuclideanSpace ℝ (Fin k))
      (hv : dist v (coordinateValue u o) ≤ w * r) :
      ∃ z : A, dist (toLp 2 (coordinateValue u z.val, proj z))
        (toLp 2 (v, proj x)) ≤ e * r := by
    have hwR : w * r ≤ r / (4096 * ((k : ℝ) + 1) ^ 2) :=
      (mul_le_mul_of_nonneg_right hwsmall hr.le).trans_eq (by ring)
    obtain ⟨z, hz, hh⟩ := h.coordinate_product_coverage hEnorm hδ hρ.le hζ.le hη.le hε.le hC
      hρcov P (fun j t x hx ht => (hreturn j t x hx ht).1)
      (fun j t x hx ht => (hreturn j t x hx ht).2) hQ projAll
      (fun x y hx hy => hprod x y hx hy) (lift x)
      (riemannianBallOf_mono g o hwR hx.2) v (by simpa only [dist_eq_norm] using hv.trans hwR)
    exact ⟨⟨z.val, z.property, hz⟩, hh⟩
  have hmodel := Metric.ghDistClosedBalls_product_of_dense_coordinate_image hA₀ p hp₀
    (coordinateValue u) proj (coordinateValue u o)
    (R := w * r / 64) (S := w * r / 8) (T := w * r)
    (d := d * r) (e := e * r) (ρ := ρ * r) (by positivity)
    (mul_nonneg hd hr.le) (mul_nonneg he hr.le) (mul_pos hρ hr)
    (by nlinarith only [mul_le_mul_of_nonneg_right herror hr.le])
    (by nlinarith only [mul_le_mul_of_nonneg_right hbuffer hr.le]) hbase
    (fun x => exists_metric_geodesic_path_of_compatible_complete_metric g hEnorm p x)
    hnear hinside hmetric hcover
  let Z : Set Y := closure (proj '' {x : A | x.val ∈ A₀})
  have hZ : IsCompact Z := isClosed_closure.isCompact
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  obtain ⟨z₀, _hz₀, hgh⟩ := hmodel
  have hcenter := Metric.ghDistClosedBalls_le_center_distance_of_geodesics
    (fun x y => exists_metric_geodesic_path_of_compatible_complete_metric g hEnorm x y)
    o p ⟨w * r / 64, by positivity⟩
  have htri := Metric.ghDistClosedBalls_triangle o p (toLp 2 (coordinateValue u p, z₀))
    ⟨w * r / 64, by positivity⟩
  refine ⟨hY, p, hmem hpo, Z, hZ, z₀, ?_⟩
  nlinarith only [htri, hcenter, hgh, hpo]
end CheegerJiangNaber
