/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerJiangNaber.Splitting.RoundedCoordinateFlow
import RicciFlow.Geometry.Metric.CoordinateCorrection

/-! A nonempty retained set and full-rank squared comparison from the original splitting map. -/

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
private theorem coordinate_correction_budget
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    {k : ℕ} {u : Fin k → M → ℝ} {o : M} {r δ ρ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ) (hδ : δ ≤ 1)
    (hρ : 0 ≤ ρ) (hρsmall : ρ ≤ 1 / (128 * ((k : ℝ) + 1)))
    {x : M} (hx : x ∈ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1)))) :
    (∀ i, |coordinateValue u o i - coordinateValue u x i| ≤ r / 64) ∧
    dist o x + ∑ i : Fin k, (2 * |coordinateValue u o i - coordinateValue u x i| +
      ρ * r) < r / 8 := by
  have hr : 0 < r := by linarith [h.radius_pos]
  let b := r / (128 * ((k : ℝ) + 1))
  have hb : 0 < b := by positivity
  have hbeq : b * (128 * ((k : ℝ) + 1)) = r := by dsimp only [b]; field_simp
  have hble : b ≤ r / 128 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hball (R : ℝ) : riemannianBallOf g o R = Metric.ball o R := by
    ext z
    change riemannianEDistOf g o z < ENNReal.ofReal R ↔ dist z o < R
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_lt_ofReal, dist_comm]
  have hxo : dist o x < b := by rw [hball, Metric.mem_ball, dist_comm] at hx; exact hx
  have ho : o ∈ riemannianBallOf g o (16 * r / 2) := by
    rw [hball]; exact Metric.mem_ball_self (by positivity)
  have hx8 : x ∈ riemannianBallOf g o (16 * r / 2) := by
    rw [hball, Metric.mem_ball, dist_comm]
    linarith only [hxo, hble, hr]
  have hLip := h.dist_coordinateValue_le_compatible hEnorm hδ ho hx8
  simp only [one_add_one_eq_two] at hLip
  have hscalar i : |coordinateValue u o i - coordinateValue u x i| ≤ 2 * dist o x := by
    have hh := PiLp.dist_apply_le (coordinateValue u o) (coordinateValue u x) i
    rw [Real.dist_eq] at hh
    exact hh.trans hLip
  refine ⟨fun i => (hscalar i).trans (by linarith only [hxo, hble]), ?_⟩
  have hs : (∑ i : Fin k, (2 * |coordinateValue u o i - coordinateValue u x i| + ρ * r)) ≤
      (k : ℝ) * (4 * dist o x + ρ * r) := by
    calc
      _ ≤ ∑ _i : Fin k, (4 * dist o x + ρ * r) :=
        Finset.sum_le_sum fun i _ => by linarith only [hscalar i]
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hρk : ρ * (128 * ((k : ℝ) + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hρsmall
  have hρkr : (k : ℝ) * ρ * r ≤ r / 128 := by
    have hkρ : (k : ℝ) * ρ ≤ 1 / 128 := by nlinarith only [hρk, hρ]
    nlinarith only [mul_le_mul_of_nonneg_right hkρ hr.le]
  have htravel : (4 * (k : ℝ) + 1) * dist o x < r / 32 := by
    have hh := mul_lt_mul_of_pos_left hxo (by positivity : 0 < 4 * (k : ℝ) + 1)
    nlinarith only [hh, hbeq, hb]
  nlinarith only [hs, hρkr, htravel, hr]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original positive-rank splitting map constructs a common retained
set and an actual finite-coordinate correction. Its image lies near the
fixed tuple level and gives a full-rank squared product-distance comparison
on the stated inner ball. Product-ball coverage is a separate conclusion. -/
theorem IsHarmonicSplittingOnBall.exists_original_coordinate_projection
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    (hn : 2 ≤ Module.finrank ℝ E) {q r a η ε β ζ ρ : ℝ}
    (hq : 0 ≤ q) (hscale : q * r ≤ a)
    (hη : 0 < η) (hηhalf : η ≤ 1 / 2) (hε : 0 < ε) (hβ : 0 < β) (hζ : 0 < ζ)
    (hρ : 0 < ρ)
    (hβsmall : 3 * β < 1 / (Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (2 / ρ) ^ Module.finrank ℝ E))
    (hRic : Geometry.Riemannian.BonnetMyers.RicciBoundedBelow g
      (-((Module.finrank ℝ E : ℝ) - 1) * q ^ 2))
    {k : ℕ} [NeZero k] {u : Fin k → M → ℝ} {o : M} {δ : ℝ}
    (hρsmall : ρ ≤ 1 / (128 * ((k : ℝ) + 1)))
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ)
    (hsmall : δ < commonCoordinateGoodSetTolerance (Module.finrank ℝ E) k a η ε β ζ) :
    let μ := riemannianVolumeMeasure I M g
    ∃ G ⊆ riemannianBallOf g o (r / 4), MeasurableSet G ∧
      μ (riemannianBallOf g o (r / 4) \ G) ≤
        ENNReal.ofReal (3 * β) * μ (riemannianBallOf g o r) ∧
      (G ∩ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1)))).Nonempty ∧
      ∃ P : Fin k → ℝ → G → G,
        (∀ j t (x : G), x.val ∈ riemannianBallOf g o (r / 8) → |t| ≤ r / 64 →
          dist x.val (P j t x).val ≤ 2 * |t| + ρ * r ∧
          ‖coordinateValue u (P j t x).val - coordinateValue u x.val -
            t • PiLp.single 2 j 1‖ ≤ (ζ + 2 * ρ) * r) ∧
        (∀ j t s (x y : G), x.val ∈ riemannianBallOf g o (r / 8) →
          y.val ∈ riemannianBallOf g o (r / 8) → |t| ≤ r / 64 → |s| ≤ r / 64 →
          |(dist (P j t x).val (P j s y).val ^ 2 -
              ‖coordinateValue u (P j t x).val - coordinateValue u (P j s y).val‖ ^ 2) -
            (dist x.val y.val ^ 2 - ‖coordinateValue u x.val - coordinateValue u y.val‖ ^ 2)| ≤
              (18 * ε + 38 * η + 8 * ζ + 20 * ρ) * r ^ 2) ∧
        let proj := RicciFlow.Geometry.coordinateCorrection
          P (coordinateValue u) (coordinateValue u o)
        (∀ x : G, x.val ∈ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1))) →
          (proj x).val ∈ riemannianBallOf g o (r / 8) ∧
          ‖coordinateValue u (proj x).val - coordinateValue u o‖ ≤
            (k : ℝ) * (ζ + 2 * ρ) * r) ∧
        ∀ x y : G, x.val ∈ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1))) →
          y.val ∈ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1))) →
          |dist (proj x).val (proj y).val ^ 2 +
            ‖coordinateValue u x.val - coordinateValue u y.val‖ ^ 2 - dist x.val y.val ^ 2| ≤
              ((k : ℝ) * (18 * ε + 38 * η + 8 * ζ + 20 * ρ) +
                4 * ((k : ℝ) * (ζ + 2 * ρ)) ^ 2) * r ^ 2 := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  have hδ : δ ≤ 1 := hsmall.le.trans (min_le_left _ _)
  have hρ32 : ρ ≤ 1 / 32 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 128 * ((k : ℝ) + 1))).mp hρsmall
    nlinarith [mul_nonneg hρ.le (Nat.cast_nonneg (α := ℝ) k)]
  obtain ⟨X, hX, hrest, G, hG, hmeas, hbad, P, hp, hP⟩ :=
    h.exists_common_rounded_coordinateFlow hEnorm hn hq hscale hη hηhalf hε hβ hζ hρ hρ32
      hβsmall hRic hsmall
  have hball (R : ℝ) : riemannianBallOf g o R = Metric.ball o R := by
    ext z
    change riemannianEDistOf g o z < ENNReal.ofReal R ↔ dist z o < R
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_lt_ofReal, dist_comm]
  have hmove j t (x : G) (hx : x.val ∈ Metric.ball o (r / 8)) (ht : |t| ≤ r / 64) :
      dist x.val (P j t x).val ≤ 2 * |t| + ρ * r := (hp j t x (hball _ ▸ hx) ht).2.1
  have hcoord j t (x : G) (hx : x.val ∈ Metric.ball o (r / 8)) (ht : |t| ≤ r / 64) :
      ‖coordinateValue u (P j t x).val - coordinateValue u x.val -
        t • PiLp.single 2 j 1‖ ≤ (ζ + 2 * ρ) * r := (hp j t x (hball _ ▸ hx) ht).2.2
  have hquad j t s (x y : G) (hx : x.val ∈ Metric.ball o (r / 8))
      (hy : y.val ∈ Metric.ball o (r / 8)) (ht : |t| ≤ r / 64) (hs : |s| ≤ r / 64) :=
    hP j t s x y (hball _ ▸ hx) (hball _ ▸ hy) ht hs
  have hnonempty : (G ∩ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1)))).Nonempty := by
    let μ := riemannianVolumeMeasure I M g
    let D := Real.exp (2 * a * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) *
      (2 / ρ) ^ Module.finrank ℝ E
    have hD : 0 < D := by positivity
    have hg := RiemannianMetricComplete.of_compatible_complete_metric g hEnorm
    have hmass := riemannianBall_volume_ne_zero_ne_top g hg o hr
    have hb : μ (riemannianBallOf g o (r / 4) \ G) <
        μ (riemannianBallOf g o r) / ENNReal.ofReal D := by
      apply hbad.trans_lt
      have hcoeff : ENNReal.ofReal (3 * β) < ENNReal.ofReal (1 / D) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hβsmall
      have hh := ENNReal.mul_lt_mul_left hmass.1 hmass.2 hcoeff
      rw [ENNReal.ofReal_div_of_pos hD, ENNReal.ofReal_one] at hh
      simpa only [div_eq_mul_inv, one_mul, mul_comm] using hh
    have ho : o ∈ riemannianBallOf g o r := by
      rw [hball]; exact Metric.mem_ball_self hr
    obtain ⟨z, hz, hnear⟩ := RicciFlow.Geometry.exists_nearby_mem_of_ricci_bad_mass
      g hEnorm o hq hr hscale hρ (by linarith) hRic hb ho (by
        simp only [dist_self, zero_add]
        nlinarith only [mul_le_mul_of_nonneg_right hρ32 hr.le, hr])
    refine ⟨z, hz.1, ?_⟩
    rw [hball, Metric.mem_ball, dist_comm]
    apply hnear.trans_le
    have hh := mul_le_mul_of_nonneg_right hρsmall hr.le
    exact hh.trans_eq (by ring)
  refine ⟨G, hG, hmeas, hbad, hnonempty, P, ?_, hP, ?_, ?_⟩
  · intro j t x hx ht
    exact (hp j t x hx ht).2
  · intro x hx
    obtain ⟨ht, hb⟩ := coordinate_correction_budget hEnorm h hδ hρ.le hρsmall hx
    obtain ⟨hinner, _, he⟩ := RicciFlow.Geometry.coordinateCorrection_control
      P (coordinateValue u) o (coordinateValue u o) (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 ≤ ρ * r) hmove hcoord x ht hb
    refine ⟨hball _ ▸ hinner, ?_⟩
    exact he.trans_eq (by ring)
  · intro x y hx hy
    obtain ⟨htx, hbx⟩ := coordinate_correction_budget hEnorm h hδ hρ.le hρsmall hx
    obtain ⟨hty, hby⟩ := coordinate_correction_budget hEnorm h hδ hρ.le hρsmall hy
    have hh := RicciFlow.Geometry.coordinateCorrection_quadratic_product_control
      P (coordinateValue u) o (coordinateValue u o) (by norm_num : (0 : ℝ) ≤ 2)
      (by positivity : 0 ≤ ρ * r) hmove hcoord hquad x y htx hty hbx hby
    convert hh using 1
    ring
end CheegerJiangNaber
