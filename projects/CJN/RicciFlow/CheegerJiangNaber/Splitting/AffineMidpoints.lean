/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Splitting.ApproximateAffineSegments
import RicciFlow.Geometry.Geodesic.IntervalLength

/-! Actual approximate metric midpoints for arbitrary inner-ball pairs,
with simultaneous midpoint control for the original splitting coordinates.
The tolerance is explicit and independent of the target rank. -/

noncomputable section
namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Tensor0SBundle Integral.Measure
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Every inner-ball pair has an actual approximate metric midpoint whose
original splitting coordinates approximate the Euclidean midpoint. -/
theorem IsHarmonicSplittingOnBall.exists_approximate_affine_midpoint
    {g : SmoothRiemannianMetric I M} (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} {u : Fin k → M → ℝ}
    {p : M} {r δ q a ε : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    (h : IsHarmonicSplittingOnBall g u p (3 * r) δ) (hε : 0 < ε)
    (hsmall : δ ≤ approximateAffineSegmentTolerance (Module.finrank ℝ E) a (ε / 4))
    {x y : M} (hx : x ∈ riemannianBallOf g p (r / 2))
    (hy : y ∈ riemannianBallOf g p (r / 2)) :
    ∃ z ∈ riemannianBallOf g p (3 * r),
      riemannianEDistOf g x z ≤ ENNReal.ofReal ((riemannianEDistOf g x y).toReal / 2 + ε * r) ∧
      riemannianEDistOf g y z ≤ ENNReal.ofReal ((riemannianEDistOf g x y).toReal / 2 + ε * r) ∧
      ‖coordinateValue u z - (1 / 2 : ℝ) •
        (coordinateValue u x + coordinateValue u y)‖ < ε * r := by
  obtain ⟨γ, hγsm, hγgeo, hγpath, hxγ, hyγ, hγlen, hγerr⟩ :=
    h.exists_approximate_affine_segment hg hn hr hq hscale hRic (by positivity : 0 < ε / 4)
      hsmall hx hy
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hreal (z w : M) : (riemannianEDistOf g z w).toReal = dist z w := by
    change (edist z w).toReal = dist z w
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg]
  rw [hreal] at hγlen
  have hxγ' : dist x (γ 0) < ε / 4 * r := by
    rw [← edist_lt_ofReal]
    exact hxγ
  have hyγ' : dist y (γ 1) < ε / 4 * r := by
    rw [← edist_lt_ofReal]
    exact hyγ
  have hlen : dist (γ 0) (γ 1) ≤ dist x y + ε / 2 * r := by
    have h1 := dist_triangle (γ 0) x (γ 1)
    have h2 := dist_triangle x y (γ 1)
    rw [dist_comm (γ 0) x] at h1
    linarith
  have hhalf0 : dist (γ 0) (γ (1 / 2)) ≤ dist (γ 0) (γ 1) / 2 := by
    have hs := geodesic_riemannianEDist_le g hγsm hγgeo (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [hγlen] at hs
    change edist (γ 0) (γ (1 / 2)) ≤ _ at hs
    have hrhs := (edist_le_ofReal (mul_nonneg (by norm_num) dist_nonneg)).mp hs
    nlinarith
  have hhalf1 : dist (γ 1) (γ (1 / 2)) ≤ dist (γ 0) (γ 1) / 2 := by
    have hs := geodesic_riemannianEDist_le g hγsm hγgeo (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [hγlen] at hs
    change edist (γ (1 / 2)) (γ 1) ≤ _ at hs
    have hrhs := (edist_le_ofReal (mul_nonneg (by norm_num) dist_nonneg)).mp hs
    rw [dist_comm] at hrhs
    nlinarith
  refine ⟨γ (1 / 2), hγpath (by constructor <;> norm_num), ?_, ?_, ?_⟩
  · rw [hreal]
    change edist x (γ (1 / 2)) ≤ _
    apply (edist_le_ofReal (by positivity)).mpr
    have ht := dist_triangle x (γ 0) (γ (1 / 2))
    nlinarith [mul_pos hε hr]
  · rw [hreal]
    change edist y (γ (1 / 2)) ≤ _
    apply (edist_le_ofReal (by positivity)).mpr
    have ht := dist_triangle y (γ 1) (γ (1 / 2))
    nlinarith [mul_pos hε hr]
  · have he := hγerr (1 / 2) (by constructor <;> norm_num)
    have heq : ((1 - (1 / 2 : ℝ)) • coordinateValue u x +
        (1 / 2 : ℝ) • coordinateValue u y) =
        (1 / 2 : ℝ) • (coordinateValue u x + coordinateValue u y) := by module
    rw [heq] at he
    exact he.trans_le (by nlinarith [mul_pos hε hr])

end CheegerJiangNaber
