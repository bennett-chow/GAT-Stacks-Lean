/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.InteriorTupleLipschitz
import RicciFlow.CheegerNaber2015.AlmostSplitting.PartialProductProjection

/-! # A true scalar level projection barely changes the other coordinates -/

noncomputable section

open Set Metric Manifold WithLp
open scoped Manifold ContDiff

namespace DifferentialGeometry.ScalarSplittingObservation

universe u
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {S δ : ℝ}

/-- Choose another coordinate of the same native splitting observation. -/
def select (b : ScalarSplittingObservation.{u} n S δ) (j : Fin b.rank) :
    ScalarSplittingObservation.{u} n S δ := { b with component := j }

/-- All coordinates of the original tuple, centered at the observed point. -/
def joint (b : ScalarSplittingObservation.{u} n S δ) (x : b.M) : Euc b.rank :=
  euclideanTuple b.tuple x - euclideanTuple b.tuple b.center

@[simp] theorem joint_apply (b : ScalarSplittingObservation.{u} n S δ) (x : b.M)
    (j : Fin b.rank) : b.joint x j = b.tuple j x - b.tuple j b.center := rfl

@[simp] theorem joint_center (b : ScalarSplittingObservation.{u} n S δ) : b.joint b.center = 0 :=
  sub_self _

theorem abs_joint_coordinate_le (b : ScalarSplittingObservation.{u} n S δ) (hn : 0 < n)
    (hδ : δ ≤ 1) {x : b.M} (hx : x ∈ ball b.center S) (j : Fin b.rank) :
    |b.joint x j| ≤ 2 * S := by
  have hh := (b.select j).abs_boundedCoordinate x
  rw [(b.select j).boundedCoordinate_eq hn hδ hx] at hh
  exact hh

private theorem sq_other_coord_le {k : ℕ} (v : Euc k) {i j : Fin k} (hij : i ≠ j) :
    (v i) ^ 2 + (v j) ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (s :=  ({i,j} : Finset (Fin k))) (t :=  Finset.univ)
    (Finset.subset_univ _) (fun l _ _ => sq_nonneg (v l))
  simpa [hij] using hh

/-- Uniformly on an original closed interior ball, projection to a specified
actual component level has small squared Pythagorean error and moves every
other coordinate by at most ε. -/
theorem exists_pos_axis_projection (n k : ℕ) (hn : 2 ≤ n) {P R ε : ℝ}
    (hP : 0 < P) (hPR : P < R) (hε : 0 < ε) :
    ∃ θ > 0, θ ≤ 1 ∧ ∀ {δ : ℝ}, δ ≤ θ →
      ∀ (b : ScalarSplittingObservation.{u} n (2 * R) δ), b.rank = k →
      ∀ j : Fin b.rank, ∃ π : closedBall b.center P → b.M,
        IsPartialProductProjection b.joint b.center {j} P ε π := by
  have hR := hP.trans hPR
  let C := (R + 1) * (9 * R + 1) + 4 * R + 2
  have hC : 0 < C := by dsimp [C]; positivity
  let s := min 1 (min (ε / C) (ε ^ 2 / C))
  have hs : 0 < s := lt_min zero_lt_one (lt_min (div_pos hε hC) (div_pos (sq_pos_of_pos hε) hC))
  have hs1 : s ≤ 1 := min_le_left ..
  have hc1 := (le_div_iff₀ hC).mp (show s ≤ ε / C from (min_le_right ..).trans (min_le_left ..))
  have hc2 := (le_div_iff₀ hC).mp
    (show s ≤ ε ^ 2 / C from (min_le_right ..).trans (min_le_right ..))
  have hsε : s ≤ ε := by
    have hh : 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg R]
    exact (le_mul_of_one_le_right hs.le hh).trans hc1
  obtain ⟨l,hl,hl1,hLip⟩ := exists_pos_interior_tuple_lipschitz.{u} n k hn
    (show 0 < P + R by positivity) (show P + R < 2 * R by linarith) hs
  obtain ⟨t,ht,hprod⟩ := exists_pos_interior_product_distortion.{u} n hn hPR hs
  let a := min t s
  have ha := lt_min ht hs
  obtain ⟨d,hd,_,hproj⟩ := exists_pos_scalar_fiber_projection_tolerance.{u} n (by omega) hR ha
  let θ := min l (min d t)
  have hθ1 : θ ≤ 1 := (min_le_left ..).trans hl1
  refine ⟨θ, lt_min hl (lt_min hd ht), hθ1, ?_⟩
  intro δ hδ b hk j
  subst k
  have hδd := hδ.trans ((min_le_right l (min d t)).trans (min_le_left ..))
  have hδt := hδ.trans ((min_le_right l (min d t)).trans (min_le_right ..))
  obtain ⟨F,hfix,hcal⟩ := hproj b.M b.metric b.complete b.center
    (Geometry.Riemannian.BonnetMyers.RicciBoundedBelow.mono_deficit hδd b.ricci)
    (b.splitting.mono hδd) j
  let inc (x : closedBall b.center P) : riemannianClosedBallOf b.metric b.center R :=
    ⟨x.val, (b.mem_riemannianClosedBall_iff hR.le).mpr (x.property.trans hPR.le)⟩
  let π (x : closedBall b.center P) := (F (inc x)).val
  have hdxy (x y : b.M) : (riemannianEDistOf b.metric x y).toReal = dist x y := rfl
  have hcal' (x : closedBall b.center P) :
      dist x.val (π x) ≤ R ∧ |dist x.val (π x) - abs (b.joint x.val j)| ≤ a := by
    simpa only [π, inc, joint_apply, hdxy] using hcal (inc x)
  have hj (x : closedBall b.center P) : b.joint (π x) j = 0 :=
    sub_eq_zero.mpr (F (inc x)).property.2
  let obs (x : closedBall b.center P) : ProjectedPoint (b.select j) P t :=
    ⟨x.val,π x,x.property,hj x,(hcal' x).1,(hcal' x).2.trans (min_le_left ..)⟩
  have hd' (x y : closedBall b.center P) :=
    hprod hδt (b.select j) (obs x) (obs y)
  let O : closedBall b.center P := ⟨b.center,mem_closedBall_self hP.le⟩
  have hbase (x : closedBall b.center P) (hx : x.val = b.center) : π x = b.center :=
    (hfix (inc x) (by change b.tuple j x.val = _; rw [hx])).trans hx
  have hrad (x : closedBall b.center P) : dist (π x) b.center ≤ dist x.val b.center + s := by
    have he := hd' x O
    change |dist x.val b.center - Real.sqrt ((b.joint x.val j - b.joint b.center j) ^ 2 +
      dist (π x) (π O) ^ 2)| ≤ s at he
    rw [hbase O rfl] at he
    have hh : dist (π x) b.center ≤ Real.sqrt ((b.joint x.val j - b.joint b.center j) ^ 2 +
        dist (π x) b.center ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      linarith only [sq_nonneg (b.joint x.val j - b.joint b.center j)]
    linarith [(abs_le.mp he).1]
  refine ⟨π,hbase,fun x => (hrad x).trans (add_le_add_right hsε _), ?_, ?_⟩
  · intro x i
    by_cases hij : i = j
    · subst i
      simp only [Finset.mem_singleton, ite_true, sub_zero]
      change |b.joint (π x) j| ≤ ε
      rw [hj,abs_zero]; exact hε.le
    simp only [Finset.mem_singleton, ite_eq_right hij]
    let v := b.joint (π x) - b.joint x.val
    have hxP : dist x.val b.center ≤ P := x.property
    have hxy := hLip (hδ.trans (min_le_left ..)) b.M b.metric b.complete b.center b.ricci b.tuple
      b.splitting x.val (π x) (by simp only [hdxy]; rw [dist_comm b.center];
                                  linarith [(hcal' x).1])
    have hnorm : ‖v‖ ≤ dist x.val (π x) * (1 + s) := by
      simpa only [v, joint, sub_sub_sub_cancel_right, dist_eq_norm, hdxy] using hxy
    have hleft := (abs_le.mp (hcal' x).2).2
    have hvs : ‖v‖ ≤ |b.joint x.val j| + (R + 1) * s := by
      nlinarith [(hcal' x).1, mul_le_mul_of_nonneg_right (hcal' x).1 hs.le,
        show a ≤ s from min_le_right ..]
    have hvsq := (sq_le_sq₀ (norm_nonneg v) (by positivity)).mpr hvs
    have hcoord := sq_other_coord_le v hij
    have hvj : v j = -(b.joint x.val j) := by change b.joint (π x) j - _ = _; rw [hj,zero_sub]; rfl
    rw [hvj, neg_sq] at hcoord
    have hab : |b.joint x.val j| ≤ 4 * R := by
      have hh := b.abs_joint_coordinate_le (by omega) (hδ.trans hθ1)
        (show x.val ∈ ball b.center (2 * R) from hxP.trans_lt (by linarith)) j
      linarith
    have hsmall : (v i) ^ 2 ≤ ε ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right hab (show 0 ≤ 2 * ((R + 1) * s) by positivity)
      have h2 := mul_le_mul_of_nonneg_right hs1 (show 0 ≤ (R + 1) ^ 2 * s by positivity)
      have hextra : 0 ≤ (4 * R + 2) * s := by positivity
      dsimp [C] at hc2
      nlinarith only [hcoord,hvsq,sq_abs (b.joint x.val j),h1,h2,hc2,hextra]
    exact (sq_le_sq₀ (abs_nonneg _) hε.le).mp (by rw [sq_abs]; exact hsmall)
  intro x y
  simp only [Finset.sum_singleton]
  let q := (b.joint x.val j - b.joint y.val j) ^ 2 + dist (π x) (π y) ^ 2
  have hq : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he := hd' x y
  change |dist x.val y.val - Real.sqrt q| ≤ s at he
  have hB : dist x.val y.val ≤ 2 * R := by
    have hxP : dist x.val b.center ≤ P := x.property
    have hyP : dist y.val b.center ≤ P := y.property
    linarith [dist_triangle_right x.val y.val b.center]
  have hsquare : |dist x.val y.val ^ 2 - (Real.sqrt q) ^ 2| ≤ ε := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg (Real.sqrt_nonneg _))]
    have hsum : dist x.val y.val + Real.sqrt q ≤ 4 * R + 1 := by
      linarith [(abs_le.mp he).1]
    apply (mul_le_mul hsum he (abs_nonneg _) (by positivity)).trans
    have hb : 4 * R + 1 ≤ C := by dsimp [C]; nlinarith [sq_nonneg R]
    simpa [mul_comm] using (mul_le_mul_of_nonneg_left hb hs.le).trans hc1
  rw [Real.sq_sqrt hq] at hsquare
  simpa only [q, add_comm] using hsquare

end DifferentialGeometry.ScalarSplittingObservation
