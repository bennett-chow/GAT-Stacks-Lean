/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerJiangNaber.Splitting.OriginalProductStrip
import RicciFlow.Topology.MetricSpace.ProductStripGH
import RicciFlow.Topology.MetricSpace.GeodesicBallCenters
import RicciFlow.Geometry.Metric.ProperGeodesic
import RicciFlow.CheegerNaber2015.Stratification.ModelClosure

/-!
Actual compact coordinate-fiber product balls from the original splitting map.
-/

noncomputable section

namespace CheegerJiangNaber
open DifferentialGeometry DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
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
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original harmonic splitting map yields an actual compact-fiber
one-line product model for exact metric balls about a nearby retained
point. Every model factor is a compact subset of the original coordinate
fiber. The parameter bounds are independent of the geometry. -/
theorem IsHarmonicSplittingOnBall.exists_nearby_coordinate_product_gh
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a η ε β ζ ρ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β)
    (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 8)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 4096)
    (hβsmall : 3 * β < 1 / (Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (2 / ρ) ^ Module.finrank ℝ E))
    (herror : Real.sqrt (18 * ε + 38 * η + 4 * ζ ^ 2) + 2 * ρ ≤ 1 / 4096)
    (hbuffer : 1 / 4096 +
      Real.sqrt ((2 * ρ + ζ) ^ 2 + 36 * ε + 76 * η + 4 * ζ ^ 2 + 2 * ρ + ζ) + ρ +
      Real.sqrt (18 * ε + 38 * η + 4 * ζ ^ 2) ≤ 1 / 512)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < coordinateCrossTimeGoodSetTolerance (Module.finrank ℝ E) k a η ε β ζ)
    (j : Fin k) :
    letI : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
    let Y := riemannianClosedBallOf g o (2 * r) ∩ {z : M | u j z = u j o}
    ∃ hY : IsCompact Y,
      letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
      ∃ p ∈ riemannianBallOf g o (ρ * r), ∃ Z : Set Y, ∃ hZ : IsCompact Z,
        letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
        ∃ z₀ : Z, Metric.ghDistClosedBalls p (toLp 2 (u j p, z₀))
          ⟨r / 4096, by linarith [h.radius_pos]⟩ ≤
            (2 * Real.sqrt ((2 * ρ + ζ) ^ 2 + 36 * ε + 76 * η + 4 * ζ ^ 2 + 2 * ρ + ζ) +
              9 * Real.sqrt (18 * ε + 38 * η + 4 * ζ ^ 2) / 2 + 11 * ρ) * r := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  have hδ1 : δ ≤ 1 := (lt_min_iff.mp (show δ < min 1 _ from hsmall)).1.le
  let : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
  obtain ⟨hY, X, hX, _hsupp, _hXe, _hspeed, G, hGS, _hG, hbad,
      _hcoord, _hcross, proj, _τ, _hτ, hprod, _hne, hcover⟩ :=
    h.exists_original_coordinate_product_strip hEnorm hn hq hscale hη hηhalf hε hβ
      hζ hζsmall hρ (by linarith) hβsmall hRic hsmall j
  let Y := riemannianClosedBallOf g o (2 * r) ∩ {z : M | u j z = u j o}
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let μ := riemannianVolumeMeasure I M g
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (2 / ρ) ^ Module.finrank ℝ E
  have hD : 0 < D := by positivity
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hbadStrict : μ (riemannianBallOf g o (r / 16) \ G) <
      μ (riemannianBallOf g o r) / ENNReal.ofReal D := by
    apply hbad.trans_lt
    have hcoeff : ENNReal.ofReal (3 * β) < ENNReal.ofReal (1 / D) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hβsmall
    have hh := ENNReal.mul_lt_mul_left hmass.1 hmass.2 hcoeff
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
      (hbuf : dist o y + ρ * r ≤ r / 16) :
      ∃ z ∈ G ∩ riemannianBallOf g o (r / 16), dist y z < ρ * r :=
    RicciFlow.Geometry.exists_nearby_mem_of_ricci_bad_mass g hEnorm o hq hr hscale hρ
      (by linarith) hRic hbadStrict hy hbuf
  obtain ⟨p, hp, hpo⟩ := hdense o ho (by
    rw [dist_self]
    nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le])
  let G₀ := G ∩ riemannianBallOf g o (r / 128)
  have hp₀ : p ∈ G₀ := ⟨hp.1, hmem (hpo.trans_le (by
    nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le]))⟩
  let d := Real.sqrt (18 * ε + 38 * η + 4 * ζ ^ 2)
  let e := Real.sqrt ((2 * ρ + ζ) ^ 2 + 36 * ε + 76 * η + 4 * ζ ^ 2 + 2 * ρ + ζ)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hnear : ∀ x ∈ Metric.closedBall p (r / 512), ∃ z ∈ G₀, dist x z ≤ ρ * r := by
    intro x hx
    have hxp : dist p x ≤ r / 512 := by simpa only [Metric.mem_closedBall, dist_comm] using hx
    have hxo : dist o x < ρ * r + r / 512 :=
      (dist_triangle o p x).trans_lt (add_lt_add_of_lt_of_le hpo hxp)
    have hxR : x ∈ riemannianBallOf g o r := hmem (hxo.trans_le (by
      nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le]))
    obtain ⟨z, hz, hdz⟩ := hdense x hxR (by
      nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le])
    refine ⟨z, ⟨hz.1, hmem ?_⟩, hdz.le⟩
    have hh := dist_triangle o x z
    nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le]
  have hinside : G ∩ Metric.closedBall p (r / 512) ⊆ G₀ := by
    intro x hx
    refine ⟨hx.1, hmem ?_⟩
    have hxp : dist p x ≤ r / 512 := by
      simpa only [Metric.mem_closedBall, dist_comm] using hx.2
    have hh := dist_triangle o p x
    nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le]
  have hbase : |u j p - u j o| + r / 4096 ≤ r / 128 := by
    have hpR : p ∈ riemannianBallOf g o ((16 * r) / 2) :=
      riemannianBallOf_mono g o (by linarith) hp.2
    have hoR : o ∈ riemannianBallOf g o ((16 * r) / 2) :=
      riemannianBallOf_mono g o (by linarith) ho
    have hh := h.dist_coordinateValue_le_compatible hEnorm hδ1 hpR hoR
    have hval := PiLp.dist_apply_le (coordinateValue u p) (coordinateValue u o) j
    change dist (u j p) (u j o) ≤ dist (coordinateValue u p) (coordinateValue u o) at hval
    rw [Real.dist_eq] at hval
    have hval' : |u j p - u j o| ≤ 2 * dist o p := by
      simpa only [one_add_one_eq_two, dist_comm p o] using hval.trans hh
    nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le]
  have hmodel := Metric.ghDistClosedBalls_product_of_dense_strip
    (G := G) (G₀ := G₀) inter_subset_left p hp₀ (u j) proj
    (R := r / 4096) (S := r / 512) (T := r / 128) (c := u j o)
    (d := d * r) (e := e * r) (ρ := ρ * r) (by positivity)
    (mul_nonneg hd hr.le) (mul_nonneg he hr.le) (mul_pos hρ hr)
    (by nlinarith only [mul_le_mul_of_nonneg_right herror hr.le])
    (by nlinarith only [mul_le_mul_of_nonneg_right hbuffer hr.le]) hbase
    (fun x => exists_metric_geodesic_path_of_compatible_complete_metric g hEnorm p x)
    hnear hinside (fun x y => (hprod x y).2)
    (fun x hx v hv => by
      obtain ⟨z, hz⟩ := hcover x hx.2 (v - u j o) hv
      refine ⟨z, ?_⟩
      simpa only [add_sub_cancel] using hz)
  let Z : Set Y := closure (proj '' {x : G | x.val ∈ G₀})
  have hZ : IsCompact Z := isClosed_closure.isCompact
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  obtain ⟨z₀, _hz₀, hgh⟩ := hmodel
  refine ⟨hY, p, hmem hpo, Z, hZ, z₀, ?_⟩
  convert hgh using 1
  ring
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An actual compact-fiber line-product model approximates the exact
closed ball at the original center. The temporary retained center costs
only its controlled displacement. This is a one-line product conclusion,
not a rank-k product or a cone-symmetry conclusion. -/
theorem IsHarmonicSplittingOnBall.exists_coordinate_product_gh
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a η ε β ζ ρ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β)
    (hζ : 0 < ζ) (hζsmall : ζ ≤ 1 / 8)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 4096)
    (hβsmall : 3 * β < 1 / (Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (2 / ρ) ^ Module.finrank ℝ E))
    (herror : Real.sqrt (18 * ε + 38 * η + 4 * ζ ^ 2) + 2 * ρ ≤ 1 / 4096)
    (hbuffer : 1 / 4096 +
      Real.sqrt ((2 * ρ + ζ) ^ 2 + 36 * ε + 76 * η + 4 * ζ ^ 2 + 2 * ρ + ζ) + ρ +
      Real.sqrt (18 * ε + 38 * η + 4 * ζ ^ 2) ≤ 1 / 512)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < coordinateCrossTimeGoodSetTolerance (Module.finrank ℝ E) k a η ε β ζ)
    (j : Fin k) :
    letI : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
    let Y := riemannianClosedBallOf g o (2 * r) ∩ {z : M | u j z = u j o}
    ∃ hY : IsCompact Y,
      letI : CompactSpace Y := isCompact_iff_compactSpace.mp hY
      ∃ p ∈ riemannianBallOf g o (ρ * r), ∃ Z : Set Y, ∃ hZ : IsCompact Z,
        letI : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
        ∃ z₀ : Z, Metric.ghDistClosedBalls o (toLp 2 (u j p, z₀))
          ⟨r / 4096, by linarith [h.radius_pos]⟩ ≤
            (2 * Real.sqrt ((2 * ρ + ζ) ^ 2 + 36 * ε + 76 * η + 4 * ζ ^ 2 + 2 * ρ + ζ) +
              9 * Real.sqrt (18 * ε + 38 * η + 4 * ζ ^ 2) / 2 + 12 * ρ) * r := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  let : ProperSpace M := properSpace_of_compatible_complete_metric g hEnorm
  obtain ⟨hY, p, hp, Z, hZ, z₀, hgh⟩ :=
    h.exists_nearby_coordinate_product_gh hEnorm hn hq hscale hη hηhalf hε hβ
      hζ hζsmall hρ hρsmall hβsmall herror hbuffer hRic hsmall j
  let Y := riemannianClosedBallOf g o (2 * r) ∩ {z : M | u j z = u j o}
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hY
  let : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  have hcenter := Metric.ghDistClosedBalls_le_center_distance_of_geodesics
    (fun x y => exists_metric_geodesic_path_of_compatible_complete_metric g hEnorm x y)
    o p ⟨r / 4096, by positivity⟩
  have hop : dist o p < ρ * r := by
    change riemannianEDistOf g o p < ENNReal.ofReal (ρ * r) at hp
    rwa [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_lt_ofReal] at hp
  have htri := Metric.ghDistClosedBalls_triangle o p (toLp 2 (u j p, z₀))
    ⟨r / 4096, by positivity⟩
  refine ⟨hY, p, hp, Z, hZ, z₀, ?_⟩
  nlinarith only [htri, hcenter, hgh, hop]
end CheegerJiangNaber
