/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.AffineSegments
import RicciFlow.CheegerJiangNaber.Splitting.DistanceUpper
import RicciFlow.Geometry.Measure.GoodPairDensity

/-! For every prescribed inner-ball pair, the original splitting map is
almost affine along a genuine minimizing segment with nearby endpoints.
Relative volume comparison and the actual sharp upper distance bound remove
the exceptional pair set. This does not establish a metric product or a
lower distance estimate for the splitting map. -/

noncomputable section
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
open RicciFlow.Geometry
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

/-- Tolerance for approximate affine minimizing segments near arbitrary
inner-ball endpoints, depending only on dimension and curvature scale. -/
def approximateAffineSegmentTolerance (n : ℕ) (a ε : ℝ) : ℝ :=
  min 1 (affineSegmentTolerance n a
    (min (ε / 2) (goodPairDensityThreshold n a (min (1 / 4) (ε / 4)))))

theorem approximateAffineSegmentTolerance_pos (n : ℕ) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < approximateAffineSegmentTolerance n a ε := by
  have hη : 0 < min (1 / 4 : ℝ) (ε / 4) := lt_min (by norm_num) (by positivity)
  exact lt_min zero_lt_one (affineSegmentTolerance_pos n a
    (lt_min (by positivity) (goodPairDensityThreshold_pos n a hη)))

private theorem norm_chord_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y x' y' : F} {L t : ℝ} (hx : ‖x' - x‖ ≤ L) (hy : ‖y' - y‖ ≤ L)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖((1 - t) • x' + t • y') - ((1 - t) • x + t • y)‖ ≤ L := by
  have he : ((1 - t) • x' + t • y') - ((1 - t) • x + t • y) =
      (1 - t) • (x' - x) + t • (y' - y) := by module
  rw [he]
  calc
    _ ≤ ‖(1 - t) • (x' - x)‖ + ‖t • (y' - y)‖ := norm_add_le _ _
    _ = (1 - t) * ‖x' - x‖ + t * ‖y' - y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    _ ≤ (1 - t) * L + t * L := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hy ht.1)
    _ = L := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every inner-ball pair is approximated by endpoints of an actual minimizing
geodesic on which the original coordinate map follows the chord of the
prescribed endpoints. This is an approximate-affinity conclusion, not a
metric product approximation or a lower distance estimate. -/
theorem IsHarmonicSplittingOnBall.exists_approximate_affine_segment
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r δ q a ε : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    (h : IsHarmonicSplittingOnBall g u p (3 * r) δ) (hε : 0 < ε)
    (hsmall : δ ≤ approximateAffineSegmentTolerance (Module.finrank ℝ E) a ε)
    {x y : M} (hx : x ∈ riemannianBallOf g p (r / 2))
    (hy : y ∈ riemannianBallOf g p (r / 2)) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I ∞ γ ∧ Geodesic.IsGeodesic (I := I) g γ ∧
      MapsTo γ (Icc (0 : ℝ) 1) (riemannianBallOf g p (3 * r)) ∧
      riemannianEDistOf g x (γ 0) < ENNReal.ofReal (ε * r) ∧
      riemannianEDistOf g y (γ 1) < ENNReal.ofReal (ε * r) ∧
      Variation.arcLength (I := I) g γ 0 1 = (riemannianEDistOf g (γ 0) (γ 1)).toReal ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖coordinateValue u (γ t) - ((1 - t) • coordinateValue u x +
          t • coordinateValue u y)‖ < ε * r := by
  let η : ℝ := min (1 / 4) (ε / 4)
  let β : ℝ := min (ε / 2) (goodPairDensityThreshold (Module.finrank ℝ E) a η)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηquarter : η ≤ 1 / 4 := min_le_left _ _
  have hηε : η ≤ ε / 4 := min_le_right _ _
  have hβ : 0 < β := lt_min (by positivity)
    (goodPairDensityThreshold_pos (Module.finrank ℝ E) a hη)
  have hβε : β ≤ ε / 2 := min_le_left _ _
  have hβD : β ≤ goodPairDensityThreshold (Module.finrank ℝ E) a η := min_le_right _ _
  have hδ1 : δ ≤ 1 := hsmall.trans (min_le_left _ _)
  have hδβ : δ ≤ affineSegmentTolerance (Module.finrank ℝ E) a β :=
    hsmall.trans (min_le_right _ _)
  have hn1 : 1 ≤ Module.finrank ℝ E := by omega
  have hRic' : ricciBoundedBelowOn g (riemannianBallOf g p (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    intro z _ v
    simpa only [Nat.cast_sub hn1, Nat.cast_one, mul_neg, neg_mul] using hRic z v
  obtain ⟨P, _, hPsub, hPmass, hPgeo⟩ :=
    h.exists_goodPairs_affine_of_tolerance hg hn hr hq hscale hRic' hβ hδβ
  have hmass := hPmass.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hβD) le_rfl)
  obtain ⟨x', hx', y', hy', hxy'⟩ := exists_nearby_good_pair_of_volume g hg p hq hr hscale hη
    (by linarith : η ≤ 1 / 2) hRic hmass hx hy
  obtain ⟨γ, hγ0, hγ1, hγsm, hγgeo, hγpath, hγlen, hγerr⟩ := hPgeo (x', y') hxy'
  have hηε' : η * r ≤ ε * r := mul_le_mul_of_nonneg_right (by linarith) hr.le
  refine ⟨γ, hγsm, hγgeo, hγpath, ?_, ?_, ?_, ?_⟩
  · rw [hγ0]
    exact hx'.trans_le (ENNReal.ofReal_le_ofReal hηε')
  · rw [hγ1]
    exact hy'.trans_le (ENNReal.ofReal_le_ofReal hηε')
  · simpa only [hγ0, hγ1] using hγlen
  · let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
    let : PseudoMetricSpace M := g.toPseudoMetricSpace
    have hnear {z z' : M} (hz : z ∈ riemannianBallOf g p (r / 2))
        (hz' : z' ∈ riemannianBallOf g z (η * r)) (hz'A : z' ∈ riemannianBallOf g p r) :
        ‖coordinateValue u z' - coordinateValue u z‖ ≤ 2 * η * r := by
      have hzbig : z ∈ riemannianBallOf g p ((3 * r) / 2) :=
        riemannianBallOf_mono g p (by linarith) hz
      have hz'big : z' ∈ riemannianBallOf g p ((3 * r) / 2) :=
        riemannianBallOf_mono g p (by linarith) hz'A
      have hball : riemannianBallOf g p ((3 * r) / 2) = Metric.ball p ((3 * r) / 2) := by
        ext w
        change riemannianEDistOf g p w < ENNReal.ofReal ((3 * r) / 2) ↔ dist w p < _
        rw [← edist_lt_ofReal, riemannianEDistOf_comm]
        rfl
      rw [hball] at hzbig hz'big
      have hd := h.dist_coordinateValue_le hg hδ1 z' hz'big z hzbig
      have hdist : dist z' z < η * r := by
        rw [← edist_lt_ofReal]
        change riemannianEDistOf g z' z < _
        rw [riemannianEDistOf_comm]
        exact hz'
      rw [dist_eq_norm] at hd
      calc
        _ ≤ (1 + 1) * dist z' z := hd
        _ ≤ 2 * η * r := by nlinarith
    have hdx := hnear hx hx' (hPsub hxy').1
    have hdy := hnear hy hy' (hPsub hxy').2
    intro t ht
    have hchord := norm_chord_sub_le hdx hdy ht
    have herr := hγerr t ht
    have htri := norm_sub_le_norm_sub_add_norm_sub (coordinateValue u (γ t))
      ((1 - t) • coordinateValue u x' + t • coordinateValue u y')
      ((1 - t) • coordinateValue u x + t • coordinateValue u y)
    have hcoef : β * r + 2 * η * r ≤ ε * r := by
      nlinarith [mul_le_mul_of_nonneg_right hβε hr.le,
        mul_le_mul_of_nonneg_right hηε hr.le]
    exact (htri.trans_lt (add_lt_add_of_lt_of_le herr hchord)).trans_le hcoef

end CheegerJiangNaber
