/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerJiangNaber.Splitting.CommonCoordinateGoodSet
import RicciFlow.CheegerJiangNaber.Splitting.CompatibleDistanceUpper
import RicciFlow.Geometry.Measure.RicciLargeSetDensity
import RicciFlow.Geometry.Metric.RoundedCoordinateMotion

/-! Actual original-coordinate flows, one retained set, and uniform returned point maps. -/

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


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The same actual coordinate flows can be returned to one retained set
using its relative bad-volume bound and global Ricci comparison. All
coordinates share the returned point maps and explicit invariant cost. -/
theorem IsHarmonicSplittingOnBall.exists_rounded_coordinateFlow_of_good_set
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    {q r a η ε β ζ ρ : ℝ} (hq : 0 ≤ q) (hr : 0 < r) (hscale : q * r ≤ a)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 32)
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    (hβsmall : 3 * β < 1 / (Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (2 / ρ) ^ Module.finrank ℝ E))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ) (hδ : δ ≤ 1)
    (X : Fin k → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : ∀ j, HasCompactSupport (X j))
    (hspeed : ∀ j z, Real.sqrt (g.inner z (X j z) (X j z)) ≤ 2)
    {G : Set M} (hG : G ⊆ riemannianBallOf g o (r / 4))
    (hbad : riemannianVolumeMeasure I M g (riemannianBallOf g o (r / 4) \ G) ≤
      ENNReal.ofReal (3 * β) * riemannianVolumeMeasure I M g (riemannianBallOf g o r))
    (hcoord :
      let hc := fun j => exists_globalIntegralCurve_of_compactSupport
        (fun y => X j y) (X j).contMDiff (hX j)
      let Φ := fun j t z => curveAt (fun y => X j y) (hc j) z t
      ∀ j, ∀ x ∈ G, ∀ t, |t| ≤ r / 4 →
        ‖coordinateValue u (Φ j t x) - coordinateValue u x - t • PiLp.single 2 j 1‖ ≤ ζ * r)
    (hcross :
      let hc := fun j => exists_globalIntegralCurve_of_compactSupport
        (fun y => X j y) (X j).contMDiff (hX j)
      let Φ := fun j t z => curveAt (fun y => X j y) (hc j) z t
      ∀ j, ∀ x ∈ G, ∀ y ∈ G, ∀ t, |t| ≤ r / 4 → ∀ s, |s| ≤ r / 4 →
        |dist (Φ j t x) (Φ j s y) ^ 2 / 2 - dist x y ^ 2 / 2 -
          (t - s) * (u j x - u j y) - (t - s) ^ 2 / 2| ≤ (9 * ε + 19 * η) * r ^ 2) :
    let hc := fun j => exists_globalIntegralCurve_of_compactSupport
      (fun y => X j y) (X j).contMDiff (hX j)
    let Φ := fun j t z => curveAt (fun y => X j y) (hc j) z t
    ∃ P : Fin k → ℝ → G → G,
      (∀ j t (x : G), x.val ∈ riemannianBallOf g o (r / 8) → |t| ≤ r / 64 →
        dist (Φ j t x) (P j t x).val ≤ ρ * r ∧
        dist x.val (P j t x).val ≤ 2 * |t| + ρ * r ∧
        ‖coordinateValue u (P j t x).val - coordinateValue u x.val -
          t • PiLp.single 2 j 1‖ ≤ (ζ + 2 * ρ) * r) ∧
      ∀ j t s (x y : G), x.val ∈ riemannianBallOf g o (r / 8) →
        y.val ∈ riemannianBallOf g o (r / 8) → |t| ≤ r / 64 → |s| ≤ r / 64 →
        |(dist (P j t x).val (P j s y).val ^ 2 -
            ‖coordinateValue u (P j t x).val - coordinateValue u (P j s y).val‖ ^ 2) -
          (dist x.val y.val ^ 2 - ‖coordinateValue u x.val - coordinateValue u y.val‖ ^ 2)| ≤
            (18 * ε + 38 * η + 8 * ζ + 20 * ρ) * r ^ 2 := by
  classical
  let hc := fun j => exists_globalIntegralCurve_of_compactSupport
    (fun y => X j y) (X j).contMDiff (hX j)
  let Φ := fun j t z => curveAt (fun y => X j y) (hc j) z t
  let μ := riemannianVolumeMeasure I M g
  let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
    (2 / ρ) ^ Module.finrank ℝ E
  have hD : 0 < D := by positivity
  have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
  have hbadStrict : μ (riemannianBallOf g o (r / 4) \ G) <
      μ (riemannianBallOf g o r) / ENNReal.ofReal D := by
    apply hbad.trans_lt
    have hcoeff : ENNReal.ofReal (3 * β) < ENNReal.ofReal (1 / D) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hβsmall
    have hh := ENNReal.mul_lt_mul_left hmass.1 hmass.2 hcoeff
    rw [ENNReal.ofReal_div_of_pos hD, ENNReal.ofReal_one] at hh
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
  have hball (R : ℝ) : riemannianBallOf g o R = Metric.ball o R := by
    ext z
    change riemannianEDistOf g o z < ENNReal.ofReal R ↔ dist z o < R
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_lt_ofReal, dist_comm]
  have hdense : ∀ y ∈ Metric.ball o (3 * r / 16), ∃ z ∈ G, dist y z ≤ ρ * r := by
    intro y hy
    have hyo := Metric.mem_ball.mp hy
    have hyR : y ∈ riemannianBallOf g o r := by
      rw [hball]
      exact Metric.mem_ball.mpr (by linarith)
    obtain ⟨z, hz, hnear⟩ := RicciFlow.Geometry.exists_nearby_mem_of_ricci_bad_mass
      g hEnorm o hq hr hscale hρ (by linarith) hRic hbadStrict hyR (by
        rw [dist_comm]
        nlinarith [mul_le_mul_of_nonneg_right hρsmall hr.le])
    exact ⟨z, hz.1, hnear.le⟩
  have hu : ∀ x ∈ Metric.ball o r, ∀ y ∈ Metric.ball o r,
      dist (coordinateValue u x) (coordinateValue u y) ≤ 2 * dist x y := by
    intro x hx y hy
    have hx' : x ∈ riemannianBallOf g o (16 * r / 2) := by
      rw [hball]; exact Metric.ball_subset_ball (by linarith) hx
    have hy' : y ∈ riemannianBallOf g o (16 * r / 2) := by
      rw [hball]; exact Metric.ball_subset_ball (by linarith) hy
    simpa only [one_add_one_eq_two] using h.dist_coordinateValue_le_compatible hEnorm hδ hx' hy'
  have hmove j t x : dist (Φ j t x) x ≤ 2 * |t| := by
    have hh := (lipschitzWith_curveAt g hEnorm (X j) (hc j)
      (by norm_num : (0 : ℝ) ≤ 2) (hspeed j) x).dist_le_mul t 0
    simpa only [Φ, curveAt_zero, Real.coe_toNNReal _ (by norm_num : (0 : ℝ) ≤ 2),
      Real.dist_eq, sub_zero] using hh
  obtain ⟨P, hp, hq⟩ := RicciFlow.Geometry.exists_rounded_coordinate_motion
    (coordinateValue u) Φ o hr hρ (hball _ ▸ hG) hdense hu hmove hcoord hcross
  refine ⟨P, ?_, ?_⟩
  · intro j t x hx ht
    exact hp j t x (hball _ ▸ hx) ht
  · intro j t s x y hx hy ht hs
    have hh := hq j t s x y (hball _ ▸ hx) (hball _ ▸ hy) ht hs
    convert hh using 1
    ring
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Original splitting smallness constructs all actual coordinate flows,
one common retained set, and point maps returning every short motion to
that set. The same maps control the transverse quadratic invariant. -/
theorem IsHarmonicSplittingOnBall.exists_common_rounded_coordinateFlow
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a η ε β ζ ρ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ)
    (hρ : 0 < ρ) (hρsmall : ρ ≤ 1 / 32)
    (hβsmall : 3 * β < 1 / (Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (2 / ρ) ^ Module.finrank ℝ E))
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < commonCoordinateGoodSetTolerance (Module.finrank ℝ E) k a η ε β ζ) :
    ∃ X : Fin k → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      ∃ hX : ∀ j, HasCompactSupport (X j),
      let hc := fun j => exists_globalIntegralCurve_of_compactSupport
        (fun y => X j y) (X j).contMDiff (hX j)
      let Φ := fun j t z => curveAt (fun y => X j y) (hc j) z t
      let μ := riemannianVolumeMeasure I M g
      (∀ j, tsupport (fun x => X j x) ⊆ riemannianBallOf g o (16 * r) ∧
        ((fun x => X j x) =ᶠ[𝓝ˢ (riemannianClosedBallOf g o (12 * r))]
          (fun x => gradFun g (u j) x)) ∧
        (∀ x, Real.sqrt (g.inner x (X j x) (X j x)) ≤ 1 + δ) ∧
        ∀ t, |t| ≤ r / 4 → MapsTo (Φ j t) (riemannianBallOf g o r)
            (riemannianBallOf g o (2 * r)) ∧
          (Measure.map (Φ j t) μ).restrict (riemannianBallOf g o (2 * r)) =
            μ.restrict (riemannianBallOf g o (2 * r))) ∧
      ∃ G ⊆ riemannianBallOf g o (r / 4), MeasurableSet G ∧
        μ (riemannianBallOf g o (r / 4) \ G) ≤
          ENNReal.ofReal (3 * β) * μ (riemannianBallOf g o r) ∧
    ∃ P : Fin k → ℝ → G → G,
      (∀ j t (x : G), x.val ∈ riemannianBallOf g o (r / 8) → |t| ≤ r / 64 →
        dist (Φ j t x) (P j t x).val ≤ ρ * r ∧
        dist x.val (P j t x).val ≤ 2 * |t| + ρ * r ∧
        ‖coordinateValue u (P j t x).val - coordinateValue u x.val -
          t • PiLp.single 2 j 1‖ ≤ (ζ + 2 * ρ) * r) ∧
      ∀ j t s (x y : G), x.val ∈ riemannianBallOf g o (r / 8) →
        y.val ∈ riemannianBallOf g o (r / 8) → |t| ≤ r / 64 → |s| ≤ r / 64 →
        |(dist (P j t x).val (P j s y).val ^ 2 -
            ‖coordinateValue u (P j t x).val - coordinateValue u (P j s y).val‖ ^ 2) -
          (dist x.val y.val ^ 2 - ‖coordinateValue u x.val - coordinateValue u y.val‖ ^ 2)| ≤
            (18 * ε + 38 * η + 8 * ζ + 20 * ρ) * r ^ 2 := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  have hδ : δ ≤ 1 := hsmall.le.trans (min_le_left _ _)
  obtain ⟨X, hX, hrest, G, hG, hmeas, hbad, hcoord, hmetric, hcross⟩ :=
    h.exists_common_coordinateFlow_good_set hEnorm hn hq hscale hη hηhalf hε hβ hζ hRic hsmall
  have hspeed j z : Real.sqrt (g.inner z (X j z) (X j z)) ≤ 2 :=
    ((hrest j).2.2.1 z).trans (by linarith)
  obtain ⟨P, hp, hP⟩ := h.exists_rounded_coordinateFlow_of_good_set hEnorm hq hr hscale hρ
    hρsmall hRic hβsmall hδ X hX hspeed hG hbad hcoord hcross
  exact ⟨X, hX, hrest, G, hG, hmeas, hbad, P, hp, hP⟩
end CheegerJiangNaber
