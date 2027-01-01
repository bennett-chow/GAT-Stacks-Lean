/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarObservationLimit
import RicciFlow.CheegerNaber2015.AlmostSplitting.DoubleBallGeometry

/-! # Uniform finite comparison from vanishing sequences of original splitting balls -/

noncomputable section

open Set Metric Manifold Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.ScalarSplittingObservation

universe u v

/-- Sequential contradiction transfers a comparison for arbitrary realized
observations to one uniform tolerance, chosen before the original manifold. -/
theorem exists_pos_tolerance_of_sequences {n : ℕ} {S : ℝ}
    (A : ∀ {δ : ℝ}, ScalarSplittingObservation.{u} n S δ → ℝ → Type v)
    (G : ∀ {δ : ℝ} (b : ScalarSplittingObservation.{u} n S δ) (τ : ℝ), A b τ → Prop)
    (h : ∀ {δ τ : ℕ → ℝ}, Tendsto δ atTop (𝓝 0) → Tendsto τ atTop (𝓝 0) →
      ∀ (b : ∀ i, ScalarSplittingObservation.{u} n S (δ i)) (a : ∀ i, A (b i) (τ i)),
        ∃ i, G (b i) (τ i) (a i)) :
    ∃ θ > 0, ∀ {δ : ℝ}, δ ≤ θ → ∀ (b : ScalarSplittingObservation.{u} n S δ)
      (a : A b θ), G b θ a := by
  classical
  by_contra! hh
  let e (i : ℕ) := 1 / ((i : ℝ) + 1)
  have he (i : ℕ) : 0 < e i := by dsimp [e]; positivity
  choose δ hδ b a hbad using fun i => hh (e i) (he i)
  have het : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds het
      (fun i => (b i).splitting.tolerance_pos.le) hδ
  obtain ⟨i,hi⟩ := h hd het b a
  exact hbad i hi

variable {n : ℕ} {S δ : ℝ} (b : ScalarSplittingObservation.{u} n S δ)

/-- A prescribed pair with enough radial room has its literal coordinate
difference controlled by its original distance. -/
theorem abs_centered_sub_le_of_room (hn : 0 < n) (x y : b.M)
    (h : dist b.center x + dist x y < S) :
    |b.centered y - b.centered x| ≤ dist x y * (1 + δ) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simp; omega⟩
  let r := (S - dist b.center x + dist x y) / 2
  have hxy : dist y x < r := by rw [dist_comm]; dsimp [r]; linarith
  have hi : riemannianBallOf b.metric x r ⊆ riemannianBallOf b.metric b.center S := by
    intro z hz
    apply b.mem_riemannianBall_iff.mpr
    have hr := b.mem_riemannianBall_iff.mp hz
    have htri := dist_triangle z x b.center
    rw [dist_comm x b.center] at htri
    dsimp [r] at hr
    linarith
  have hh := abs_sub_le_radial_dist_mul_of_gradient_bound b.metric b.complete x
    (by linarith [b.splitting.tolerance_pos] : 0 ≤ 1 + δ)
    (((b.splitting.smooth b.component).of_le (by simp)).mono hi)
    (fun z hz => b.splitting.gradient b.component z (hi hz)) (b.mem_riemannianBall_iff.mpr hxy)
  have hd : (riemannianEDistOf b.metric x y).toReal = dist x y := rfl
  simpa only [centered, sub_sub_sub_cancel_right, hd] using hh

/-- An actual point and a candidate calibrated projection to the centered
level, with separate bounds on its starting radius and displacement. -/
structure ProjectedPoint {R : ℝ} (b : ScalarSplittingObservation.{u} n (2 * R) δ) (P τ : ℝ) where
  point : b.M
  projected : b.M
  inside : dist point b.center ≤ P
  level : b.centered projected = 0
  travel : dist point projected ≤ R
  calibration : |dist point projected - abs (b.centered point)| ≤ τ

/-- Every pair of actual calibrated projections on a fixed closed interior
ball obeys a uniform product-distance comparison, from data on B₂R. -/
theorem exists_pos_interior_product_distortion (n : ℕ) (hn : 2 ≤ n) {P R ε : ℝ}
    (hPR : P < R) (hε : 0 < ε) :
    ∃ θ > 0, ∀ {δ : ℝ}, δ ≤ θ → ∀ (b : ScalarSplittingObservation.{u} n (2 * R) δ)
      (x y : ProjectedPoint b P θ),
      |dist x.point y.point - Real.sqrt ((b.centered x.point - b.centered y.point) ^ 2 +
        dist x.projected y.projected ^ 2)| ≤ ε := by
  classical
  let A {δ : ℝ} (b : ScalarSplittingObservation.{u} n (2 * R) δ) (τ : ℝ) :=
    ProjectedPoint b P τ × ProjectedPoint b P τ
  let G {δ : ℝ} (b : ScalarSplittingObservation.{u} n (2 * R) δ) (τ : ℝ) (a : A b τ) :=
    |dist a.1.point a.2.point - Real.sqrt ((b.centered a.1.point - b.centered a.2.point) ^ 2 +
      dist a.1.projected a.2.projected ^ 2)| ≤ ε
  suffices H : ∃ θ > 0, ∀ {δ}, δ ≤ θ → ∀ (b : ScalarSplittingObservation.{u} n (2 * R) δ)
      (a : A b θ), G b θ a by
    obtain ⟨θ,hθ,hh⟩ := H
    exact ⟨θ,hθ,fun hδ b x y => hh hδ b (x,y)⟩
  apply exists_pos_tolerance_of_sequences A G
  intro δ τ hδ hτ b a
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let o := PointedUltralimit.base U (fun i => (b i).center)
  let v := limitCoordinate b U
  let L := PointedUltralimit U (fun i => (b i).center)
  let X (w : ∀ i, ProjectedPoint (b i) P (τ i)) : L :=
    ⟨fun i => (w i).point, P, Eventually.of_forall fun i => (w i).inside⟩
  let Z (w : ∀ i, ProjectedPoint (b i) P (τ i)) : L :=
    ⟨fun i => (w i).projected, R + P, Eventually.of_forall fun i =>
      (dist_triangle _ (w i).point _).trans (add_le_add
        (show dist (w i).projected (w i).point ≤ R by rw [dist_comm]; exact (w i).travel)
        (w i).inside)⟩
  have hDU := hδ.mono_left hU
  have hTU := hτ.mono_left hU
  have hR : 0 < R := lt_of_le_of_lt (dist_nonneg.trans (a 0).1.inside) hPR
  have hin (w) : X w ∈ ball o R := (le_of_tendsto_of_tendsto' (PointedUltralimit.tendsto_dist
    (X w) o) tendsto_const_nhds fun i => (w i).inside).trans_lt hPR
  have hzin (w) : Z w ∈ ball o (2 * R) := by
    apply lt_of_le_of_lt (le_of_tendsto_of_tendsto' (PointedUltralimit.tendsto_dist (Z w) o)
      tendsto_const_nhds (fun i => (dist_triangle _ (w i).point _).trans
        (add_le_add (show dist (w i).projected (w i).point ≤ R by
          rw [dist_comm]; exact (w i).travel) (w i).inside)))
    linarith
  have hvx (w) := tendsto_centered_of_mem b U (by omega) hDU
    (ball_subset_ball (show R ≤ 2 * R by linarith) (hin w))
  have hvz (w) : v (Z w) = 0 := by
    apply tendsto_nhds_unique (tendsto_centered_of_mem b U (by omega) hDU (hzin w))
    simpa only [Z, (w _).level] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0))
  have hvo : v o = 0 := by
    apply tendsto_nhds_unique (tendsto_centered_of_mem b U (by omega) hDU (mem_ball_self
      (show 0 < 2 * R by positivity)))
    simpa only [o, PointedUltralimit.base_point, centered_center] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) U (𝓝 0))
  have hsz (w) : dist (X w) (Z w) ≤ R :=
    le_of_tendsto_of_tendsto' (PointedUltralimit.tendsto_dist (X w) (Z w)) tendsto_const_nhds
      (fun i => (w i).travel)
  have hcal (w) : dist (X w) (Z w) = |v (Z w) - v (X w)| := by
    have hl := ((PointedUltralimit.tendsto_dist (X w) (Z w)).sub (hvx w).abs).abs
    have hh := le_of_tendsto_of_tendsto' hl hTU (fun i => (w i).calibration)
    rw [hvz, zero_sub, abs_neg]
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  let x := fun i => (a i).1
  let y := fun i => (a i).2
  have he := (locally_scalar_product b U hn hU hDU).dist_sq_eq_of_calibrated_projections
    (PointedUltralimit.exists_geodesic fun i => (b i).exists_segment (by omega)) (hin x) (hin y)
    (hsz x) (hsz y) (hcal x) (hcal y) ((hvz x).trans hvo.symm) ((hvz y).trans hvo.symm)
  have he' := congrArg Real.sqrt he
  rw [Real.sqrt_sq dist_nonneg] at he'
  have hQ := (((hvx x).sub (hvx y)).pow 2).add ((PointedUltralimit.tendsto_dist (Z x) (Z y)).pow 2)
  have hlim := ((PointedUltralimit.tendsto_dist (X x) (X y)).sub hQ.sqrt).abs
  have hsmall := hlim.eventually_lt_const (show |dist (X x) (X y) - _| < ε by
    rw [he', sub_self, abs_zero]; exact hε)
  obtain ⟨i,hi⟩ := hsmall.exists
  exact ⟨i,hi.le⟩

end DifferentialGeometry.ScalarSplittingObservation
