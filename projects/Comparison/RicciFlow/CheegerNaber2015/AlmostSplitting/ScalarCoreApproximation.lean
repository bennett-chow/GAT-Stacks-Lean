/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.RadialProductIdentity
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarInteriorProduct

/-! # Original scalar fiber projections and radial lifts on an inner core -/

noncomputable section

open Set Metric Manifold WithLp
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.ScalarSplittingObservation

open Geometry.Riemannian Geometry.Riemannian.BonnetMyers

universe u

/-- Base level inside the actual original splitting domain. -/
def sourceLevel {n : ℕ} {S δ : ℝ} (b : ScalarSplittingObservation.{u} n S δ) : Set b.M :=
  scalarLevelInBall (riemannianBallOf b.metric b.center S) (b.tuple b.component) b.center

theorem sourceLevel_centered_eq_zero {n : ℕ} {S δ : ℝ} {b : ScalarSplittingObservation.{u} n S δ}
    (y : b.sourceLevel) : b.centered y.val = 0 := sub_eq_zero.mpr y.property.2

/-- An arbitrarily accurate source-level retraction with original scalar
component and pairwise product-distance control on the closed inner core. -/
theorem exists_pos_core_projection (n : ℕ) (hn : 2 ≤ n) {P R η : ℝ}
    (hR : 0 < R) (hPR : P < R) (hη : 0 < η) :
    ∃ θ > 0, ∀ {δ : ℝ}, δ ≤ θ → ∀ b : ScalarSplittingObservation.{u} n (2 * R) δ,
      ∃ π : closedBall b.center P → b.sourceLevel,
        (∀ x, b.centered x.val = 0 → (π x).val = x.val) ∧
        (∀ x, dist x.val (π x).val ≤ |b.centered x.val| + η) ∧
        ∀ x y, |dist (toLp 2 (b.centered x.val, π x)) (toLp 2 (b.centered y.val, π y)) -
          dist x.val y.val| ≤ η := by
  obtain ⟨θ,hθ,hgood⟩ := exists_pos_interior_product_distortion.{u} n hn hPR hη
  let τ := min θ η
  have hτ : 0 < τ := lt_min hθ hη
  obtain ⟨d,hd,_,hp⟩ := exists_pos_scalar_fiber_projection_tolerance.{u} n (by omega) hR hτ
  refine ⟨min d θ, lt_min hd hθ, ?_⟩
  intro δ hδ b
  have hδd := hδ.trans (min_le_left d θ)
  obtain ⟨pr, hfix, hcal⟩ := hp b.M b.metric b.complete b.center
    (RicciBoundedBelow.mono_deficit hδd b.ricci) (b.splitting.mono hδd) b.component
  let inc (x : closedBall b.center P) : riemannianClosedBallOf b.metric b.center R :=
    ⟨x.val, (b.mem_riemannianClosedBall_iff hR.le).mpr (x.property.trans hPR.le)⟩
  let π (x : closedBall b.center P) : b.sourceLevel := pr (inc x)
  have hdxy (x y : b.M) : (riemannianEDistOf b.metric x y).toReal = dist x y := rfl
  have hcal' (x : closedBall b.center P) :
      dist x.val (π x).val ≤ R ∧ |dist x.val (π x).val - abs (b.centered x.val)| ≤ τ := by
    simpa only [π, inc, centered, hdxy] using hcal (inc x)
  let obs (x : closedBall b.center P) : ProjectedPoint b P θ :=
    ⟨x.val,(π x).val,x.property,sourceLevel_centered_eq_zero (π x),(hcal' x).1,
      (hcal' x).2.trans (min_le_left ..)⟩
  refine ⟨π, fun x hx => hfix (inc x) (sub_eq_zero.mp hx), ?_, ?_⟩
  · intro x
    linarith [(abs_le.mp (hcal' x).2).2, show τ ≤ η from min_le_right ..]
  intro x y
  have hh := hgood (hδ.trans (min_le_right d θ)) b (obs x) (obs y)
  let F (t : closedBall b.center P) := toLp 2 (b.centered t.val, π t)
  have hsq := prod_dist_sq_eq_of_L2 (F x) (F y)
  change dist (F x) (F y) ^ 2 = dist (b.centered x.val) (b.centered y.val) ^ 2 +
    dist (π x).val (π y).val ^ 2 at hsq
  rw [Real.dist_eq, sq_abs] at hsq
  change |dist x.val y.val - Real.sqrt ((b.centered x.val - b.centered y.val) ^ 2 +
    dist (π x).val (π y).val ^ 2)| ≤ η at hh
  rw [← hsq, Real.sqrt_sq dist_nonneg, abs_sub_comm] at hh
  exact hh

/-- Every buffered target product point lifts to its exact scalar level
inside the smaller source core, with nearly calibrated travel from the
prescribed original transverse point. -/
theorem exists_pos_core_level_lift (n : ℕ) (hn : 2 ≤ n) {Q P R η : ℝ}
    (hQ : 0 < Q) (hQP : Q < P) (hPR : P < R) (hη : 0 < η) :
    ∃ θ > 0, ∀ {δ : ℝ}, δ ≤ θ → ∀ (b : ScalarSplittingObservation.{u} n (2 * R) δ)
      (y : b.sourceLevel) (a : ℝ), a ^ 2 + dist y.val b.center ^ 2 ≤ Q ^ 2 →
      ∃ x ∈ closedBall b.center P, b.centered x = a ∧ dist x y.val ≤ |a| + η := by
  have hP := hQ.trans hQP
  have hR := hP.trans hPR
  let E := P ^ 2 - Q ^ 2
  have hE : 0 < E := sub_pos.mpr ((sq_lt_sq₀ hQ.le hP.le).mpr hQP)
  obtain ⟨θ,hθ,hrad⟩ := exists_pos_radial_product_comparison.{u} n hn
    (show P + R < 2 * R by linarith) hE
  let s := min θ (min η (R - Q))
  have hs : 0 < s := lt_min hθ (lt_min hη (by linarith))
  have hsθ : s ≤ θ := min_le_left ..
  have hsη : s ≤ η := (min_le_right ..).trans (min_le_left ..)
  have hsR : s ≤ R - Q := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨d,hd,hd1,hlift⟩ := exists_pos_interior_scalar_level_tolerance.{u} n (by omega) hP
    hQ.le (show P + Q < 2 * R by linarith) hs
  refine ⟨min d θ, lt_min hd hθ, ?_⟩
  intro δ hδ b y a hsize
  have hδd := hδ.trans (min_le_left d θ)
  have hweak : RicciBoundedBelow b.metric (-((n - 1 : ℕ) : ℝ)) := by
    simpa using RicciBoundedBelow.mono_deficit (hδd.trans hd1) b.ricci
  have ha : |a| ≤ Q := (sq_le_sq₀ (abs_nonneg _) hQ.le).mp
    (by rw [sq_abs]; linarith [sq_nonneg (dist y.val b.center)])
  have hy : dist y.val b.center ≤ P := ((sq_le_sq₀ dist_nonneg hQ.le).mp
    (by linarith only [hsize, sq_nonneg a])).trans hQP.le
  let bval := a + b.tuple b.component b.center
  have hval : bval - b.tuple b.component y.val = a := by
    dsimp [bval]; rw [y.property.2]; ring
  obtain ⟨z,_,hz,hcal⟩ := hlift b.M b.metric b.complete b.center hweak (b.splitting.mono hδd)
    b.component y.val ((b.mem_riemannianClosedBall_iff hP.le).mpr hy) bval (hval ▸ ha)
  have hzc : b.centered z = a := by dsimp [centered]; rw [hz]; dsimp [bval]; ring
  have hyc := sourceLevel_centered_eq_zero y
  rw [hval] at hcal
  change dist y.val z ≤ |a| + s at hcal
  let edge : CalibratedEdge b P R θ :=
    ⟨y.val,z,hy,by linarith,by rw [hzc, hyc, sub_zero]; linarith⟩
  have he := hrad (hδ.trans (min_le_right d θ)) b edge
  change |(dist z b.center ^ 2 - (b.centered z) ^ 2) -
    (dist y.val b.center ^ 2 - (b.centered y.val) ^ 2)| ≤ E at he
  rw [hzc, hyc] at he
  refine ⟨z, (sq_le_sq₀ dist_nonneg hP.le).mp ?_, hzc, ?_⟩
  · dsimp [E] at he
    linarith only [(abs_le.mp he).2, hsize]
  · rw [dist_comm]; linarith

end DifferentialGeometry.ScalarSplittingObservation
