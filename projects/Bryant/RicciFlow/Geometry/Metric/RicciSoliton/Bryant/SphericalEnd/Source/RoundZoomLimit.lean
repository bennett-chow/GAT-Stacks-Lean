/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundZoomCoordinates
import Mathlib.Topology.Compactness.Compact

/-! # Distance limits of round slices at vanishing length scales -/
noncomputable section
open Set Filter Topology Metric DifferentialGeometry DifferentialGeometry.Geometry Manifold
open scoped Manifold ENNReal
namespace BryantBlueprint.SphericalEnd

private local instance : ConnectedSpace RoundLink := Subtype.connectedSpace
  (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
    (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))

theorem roundCylinderLength_triangle (t : Iio (0 : ℝ)) (x o y : RoundCylinder) :
    roundCylinderLength t x y ≤ roundCylinderLength t o x + roundCylinderLength t o y := by
  let G := cylinderSliceMetric t
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨riemannianEDistOf_ne_top G _ _,riemannianEDistOf_ne_top G _ _⟩)
    (riemannianEDistOf_triangle G x o y)
  rwa [ENNReal.toReal_add (riemannianEDistOf_ne_top G _ _) (riemannianEDistOf_ne_top G _ _),
    riemannianEDistOf_comm G x o] at h

/-- The radial map is uniformly asymptotically isometric on each bounded intrinsic
ball, irrespective of its moving center. Here the radius after magnification is `k R`. -/
theorem roundZoomMap_ball_bounds (t : Iio (0 : ℝ)) {k D : ℝ} (hk : 0 < k) (hD : 0 ≤ D)
    (hR : D ≤ k * sliceRadius t) (o x y : RoundCylinder)
    (hx : k * roundCylinderLength t o x ≤ D) (hy : k * roundCylinderLength t o y ≤ D) :
    let δ := D / (k * sliceRadius t)
    (1 - δ)^2 * (k * roundCylinderLength t x y) ≤
      dist (roundZoomMap t k o x) (roundZoomMap t k o y) ∧
      dist (roundZoomMap t k o x) (roundZoomMap t k o y) ≤
        (1 + δ) * (k * roundCylinderLength t x y) := by
  let R := sliceRadius t
  let δ := D/(k*R)
  have hR₀ : 0 < R := sliceRadius_pos t
  have hδ : 0 ≤ δ := div_nonneg hD (mul_pos hk hR₀).le
  have hdR : δ*R = D/k := by dsimp [δ]; field_simp
  have hz (w : RoundCylinder) (hw : k * roundCylinderLength t o w ≤ D) :
      |w.2 - o.2| ≤ δ * R := by
    rw [abs_sub_comm,hdR,le_div_iff₀ hk,mul_comm]
    exact (mul_le_mul_of_nonneg_left (roundCylinderLength_components t o w).2 hk.le).trans hw
  apply roundZoomMap_dist_bounds t hk hδ ((div_le_one (mul_pos hk hR₀)).mpr hR)
    o x y (hz x hx) (hz y hy)
  have h := ((roundCylinderLength_components t x y).1).trans (roundCylinderLength_triangle t x o y)
  have h' : k * (R * sphereAngle x.1 y.1) ≤ 2*D := by
    nlinarith only [mul_le_mul_of_nonneg_left h hk.le,hx,hy]
  change _ ≤ 2*(D/(k*R))
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos hk hR₀)]
  nlinarith only [h']

/-- Distortion tends to zero for each pair of bounded moving points, even when
the round slice time itself varies. -/
theorem tendsto_roundZoomMap_dist (t : ℕ → Iio (0 : ℝ)) (k : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hr : Tendsto (fun n => k n * sliceRadius (t n)) atTop atTop)
    (o x y : ℕ → RoundCylinder) {D d : ℝ} (hD : 0 ≤ D)
    (hx : ∀ᶠ n in atTop, k n * roundCylinderLength (t n) (o n) (x n) ≤ D)
    (hy : ∀ᶠ n in atTop, k n * roundCylinderLength (t n) (o n) (y n) ≤ D)
    (hd : Tendsto (fun n => k n * roundCylinderLength (t n) (x n) (y n)) atTop (𝓝 d)) :
    Tendsto (fun n => dist (roundZoomMap (t n) (k n) (o n) (x n))
      (roundZoomMap (t n) (k n) (o n) (y n))) atTop (𝓝 d) := by
  have he := hr.const_div_atTop D
  have hbounds := hx.and (hy.and (tendsto_atTop.1 hr D))
  have hl := (((tendsto_const_nhds (x := (1:ℝ))).sub he).pow 2).mul hd
  have hu := ((tendsto_const_nhds (x := (1:ℝ))).add he).mul hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hl) (by simpa using hu)
  · filter_upwards [hbounds] with n hn
    exact (roundZoomMap_ball_bounds _ (hk n) hD hn.2.2 _ _ _ hn.1 hn.2.1).1
  · filter_upwards [hbounds] with n hn
    exact (roundZoomMap_ball_bounds _ (hk n) hD hn.2.2 _ _ _ hn.1 hn.2.1).2

/-- A pointwise limit of distance matrices from a fixed proper metric space is
realized there if one basepoint stays bounded. No separability of the index set
is required. A single ultrafilter selects simultaneous limits of all coordinates. -/
theorem exists_isometry_of_approximants {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [ProperSpace Y] (f : ℕ → X → Y) (b : X) (o : Y) (hb : ∀ n, f n b = o)
    (h : ∀ x y, Tendsto (fun n => dist (f n x) (f n y)) atTop (𝓝 (dist x y))) :
    ∃ e : X → Y, Isometry e := by
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hx (x : X) : ∃ q : Y, Tendsto (fun n => f n x) (U : Filter ℕ) (𝓝 q) := by
    let r := dist x b + 1
    have he := (h x b).eventually_le_const (show dist x b < r by dsimp [r]; linarith)
    have he' : ∀ᶠ n in U, f n x ∈ closedBall o r := hU (he.mono fun n hn => by
      simpa only [mem_closedBall,hb] using hn)
    exact ((isCompact_closedBall o r).ultrafilter_le_nhds' (U.map (fun n => f n x)) he').imp
      (fun _ q => q.2)
  choose e he using hx
  exact ⟨e,Isometry.of_dist_eq fun x y => tendsto_nhds_unique ((he x).dist (he y))
    ((h x y).mono_left hU)⟩

/-- Any spatial metric limit represented by distances of magnified round points
embeds isometrically in four-space. Its image is closed when the limit is complete. -/
theorem exists_isometry_of_roundZoom_distances {X : Type*} [MetricSpace X] [Nonempty X]
    (t : ℕ → Iio (0 : ℝ)) (k : ℕ → ℝ) (hk : ∀ n, 0 < k n)
    (hr : Tendsto (fun n => k n * sliceRadius (t n)) atTop atTop) (φ : ℕ → X → RoundCylinder)
    (h : ∀ x y, Tendsto (fun n => k n * roundCylinderLength (t n) (φ n x) (φ n y))
      atTop (𝓝 (dist x y))) : ∃ e : X → Euc 4, Isometry e := by
  let b : X := Classical.arbitrary _
  let f (n : ℕ) (x : X) := roundZoomMap (t n) (k n) (φ n b) (φ n x)
  apply exists_isometry_of_approximants f b 0 (fun _ => roundZoomMap_center ..)
  intro x y
  let D := max (dist b x) (dist b y) + 1
  have hx : dist b x < D := by dsimp [D]; linarith [le_max_left (dist b x) (dist b y)]
  have hy : dist b y < D := by dsimp [D]; linarith [le_max_right (dist b x) (dist b y)]
  exact tendsto_roundZoomMap_dist t k hk hr _ _ _ (dist_nonneg.trans hx.le)
    ((h b x).eventually_le_const hx) ((h b y).eventually_le_const hy) (h x y)

end BryantBlueprint.SphericalEnd
