/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/

import RicciFlow.CheegerJiangNaber.Splitting.OriginalCoordinateProjection

/-!
Full-coordinate product coverage from actual returned motions of the original splitting map.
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

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original map's joint differential bound verifies the travel
budget for full-coordinate product coverage. Every target in the stated
small coordinate ball is reached up to the explicit accumulated error. -/
theorem IsHarmonicSplittingOnBall.coordinate_product_coverage
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g)
    {k : ℕ} [NeZero k] {u : Fin k → M → ℝ} {o : M} {r δ ρ ζ η ε E₀ : ℝ}
    (h : IsHarmonicSplittingOnBall g u o (16 * r) δ) (hδ : δ ≤ 1)
    (hρ : 0 ≤ ρ) (hζ : 0 ≤ ζ) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hE : 0 ≤ E₀)
    (hρsmall : ρ ≤ 1 / (4096 * ((k : ℝ) + 1) ^ 2))
    {G : Set M} (P : Fin k → ℝ → G → G)
    (hmove : ∀ j t (x : G), x.val ∈ riemannianBallOf g o (r / 8) → |t| ≤ r / 64 →
      dist x.val (P j t x).val ≤ 2 * |t| + ρ * r)
    (hcoord : ∀ j t (x : G), x.val ∈ riemannianBallOf g o (r / 8) → |t| ≤ r / 64 →
      ‖coordinateValue u (P j t x).val - coordinateValue u x.val -
        t • PiLp.single 2 j 1‖ ≤ (ζ + 2 * ρ) * r)
    (hQ : ∀ j t s (x y : G), x.val ∈ riemannianBallOf g o (r / 8) →
      y.val ∈ riemannianBallOf g o (r / 8) → |t| ≤ r / 64 → |s| ≤ r / 64 →
      |(dist (P j t x).val (P j s y).val ^ 2 -
          ‖coordinateValue u (P j t x).val - coordinateValue u (P j s y).val‖ ^ 2) -
        (dist x.val y.val ^ 2 - ‖coordinateValue u x.val - coordinateValue u y.val‖ ^ 2)| ≤
          (18 * ε + 38 * η + 8 * ζ + 20 * ρ) * r ^ 2)
    {Y : Type*} [MetricSpace Y] (proj : G → Y)
    (hproduct : ∀ x y : G,
      x.val ∈ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1))) →
      y.val ∈ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1))) →
      |dist (proj x) (proj y) ^ 2 + ‖coordinateValue u x.val - coordinateValue u y.val‖ ^ 2 -
        dist x.val y.val ^ 2| ≤ E₀ * r ^ 2)
    (x : G) (hx : x.val ∈ riemannianBallOf g o (r / (4096 * ((k : ℝ) + 1) ^ 2)))
    (v : EuclideanSpace ℝ (Fin k))
    (hv : ‖v - coordinateValue u o‖ ≤ r / (4096 * ((k : ℝ) + 1) ^ 2)) :
    ∃ y : G, y.val ∈ riemannianBallOf g o (r / (128 * ((k : ℝ) + 1))) ∧
      dist (toLp 2 (coordinateValue u y.val, proj y)) (toLp 2 (v, proj x)) ≤
        ((k : ℝ) * (ζ + 2 * ρ) +
          Real.sqrt ((k : ℝ) * (18 * ε + 38 * η + 8 * ζ + 20 * ρ) + E₀) +
          (k : ℝ) * ρ + Real.sqrt E₀) * r := by
  classical
  have hr : 0 < r := by linarith [h.radius_pos]
  let w := r / (4096 * ((k : ℝ) + 1) ^ 2)
  let R := r / (128 * ((k : ℝ) + 1))
  have hw : 0 < w := by positivity
  have hR : 0 < R := by positivity
  have hweq : w * (4096 * ((k : ℝ) + 1) ^ 2) = r := by dsimp only [w]; field_simp
  have hReq : w * (32 * ((k : ℝ) + 1)) = R := by dsimp only [w, R]; field_simp; ring
  have hwle : w ≤ r / 4096 := by
    have hn : 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith only [hweq, mul_le_mul_of_nonneg_left hn hw.le]
  have hRle : R ≤ r / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 128 * ((k : ℝ) + 1))).mpr
    nlinarith [mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) k)]
  have hball (s : ℝ) : riemannianBallOf g o s = Metric.ball o s := by
    ext z
    change riemannianEDistOf g o z < ENNReal.ofReal s ↔ dist z o < s
    rw [riemannianEDistOf_eq_riemannianEDist g hEnorm,
      ← IsRiemannianManifold.out (I := I), edist_lt_ofReal, dist_comm]
  have hxo : dist o x.val < w := by rw [hball, Metric.mem_ball, dist_comm] at hx; exact hx
  have ho : o ∈ riemannianBallOf g o (16 * r / 2) := by
    rw [hball]; exact Metric.mem_ball_self (by positivity)
  have hx8 : x.val ∈ riemannianBallOf g o (16 * r / 2) := by
    rw [hball, Metric.mem_ball, dist_comm]
    linarith only [hxo, hwle, hr]
  have hLip := h.dist_coordinateValue_le_compatible hEnorm hδ ho hx8
  simp only [one_add_one_eq_two] at hLip
  have hscalar i : |v i - coordinateValue u x.val i| ≤ w + 2 * dist o x.val := by
    have h₁ := PiLp.norm_apply_le (v - coordinateValue u o) i
    change |v i - coordinateValue u o i| ≤ ‖v - coordinateValue u o‖ at h₁
    have h₂ := PiLp.dist_apply_le (coordinateValue u o) (coordinateValue u x.val) i
    rw [Real.dist_eq] at h₂
    have hh := abs_sub_le (v i) (coordinateValue u o i) (coordinateValue u x.val i)
    linarith only [h₁, h₂, hh, hv, hLip]
  have ht i : |v i - coordinateValue u x.val i| ≤ r / 64 := by
    linarith only [hscalar i, hxo, hwle, hr]
  have hρr : ρ * r ≤ w := by
    have hh := mul_le_mul_of_nonneg_right hρsmall hr.le
    exact hh.trans_eq (by dsimp only [w]; ring)
  have hbudget : dist o x.val + ∑ i : Fin k,
      (2 * |v i - coordinateValue u x.val i| + ρ * r) < R := by
    have hs : (∑ i : Fin k, (2 * |v i - coordinateValue u x.val i| + ρ * r)) ≤
        (k : ℝ) * (2 * w + 4 * dist o x.val + ρ * r) := by
      calc
        _ ≤ ∑ _i : Fin k, (2 * w + 4 * dist o x.val + ρ * r) :=
          Finset.sum_le_sum fun i _ => by linarith only [hscalar i]
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdx := mul_lt_mul_of_pos_left hxo (by positivity : 0 < 4 * (k : ℝ) + 1)
    have hρk := mul_le_mul_of_nonneg_left hρr (Nat.cast_nonneg (α := ℝ) k)
    have hkw : 0 ≤ (k : ℝ) * w := by positivity
    nlinarith only [hs, hdx, hρk, hReq, hkw, hw]
  have hsub {z : M} (hz : z ∈ Metric.ball o R) : z ∈ riemannianBallOf g o (r / 8) := by
    rw [hball]; exact Metric.ball_subset_ball hRle hz
  obtain ⟨y, hy, hdist⟩ := RicciFlow.Geometry.coordinateCorrection_product_coverage
    P (coordinateValue u) proj o (by positivity : 0 ≤ r / 64) (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 ≤ ρ * r) (by positivity : 0 ≤ (18 * ε + 38 * η + 8 * ζ + 20 * ρ) * r ^ 2)
    (mul_nonneg hE (sq_nonneg r))
    (fun j t z hz ht => hmove j t z (hsub hz) ht)
    (fun j t z hz ht => hcoord j t z (hsub hz) ht)
    (fun j t s z a hz ha ht hs => hQ j t s z a (hsub hz) (hsub ha) ht hs)
    (fun z a hz ha => hproduct z a (hball _ ▸ hz) (hball _ ▸ ha)) x v ht hbudget
  refine ⟨y, hball _ ▸ hy, ?_⟩
  apply hdist.trans_eq
  rw [show (k : ℝ) * ((18 * ε + 38 * η + 8 * ζ + 20 * ρ) * r ^ 2) + E₀ * r ^ 2 =
    ((k : ℝ) * (18 * ε + 38 * η + 8 * ζ + 20 * ρ) + E₀) * r ^ 2 by ring,
    Real.sqrt_mul (by positivity : 0 ≤ (k : ℝ) * (18 * ε + 38 * η + 8 * ζ + 20 * ρ) + E₀),
    Real.sqrt_mul hE, Real.sqrt_sq_eq_abs, abs_of_pos hr]
  ring
end CheegerJiangNaber
