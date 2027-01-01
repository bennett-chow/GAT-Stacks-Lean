/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Product

/-! Angular approximations of links induce radial approximations of split metric cones. -/

noncomputable section

open Set WithLp

namespace Metric.EuclideanCone

variable {Z W : Type*}

/-- Carry a point to the same radius with a relabeled direction, including the empty link. -/
def mapLink (f : Z → W) : EuclideanCone Z → EuclideanCone W
  | vertex => vertex
  | ray r z => ray r (f z)

@[simp] theorem radius_mapLink (f : Z → W) (x : EuclideanCone Z) :
    (mapLink f x).radius = x.radius := by cases x <;> rfl

variable [MetricSpace Z] [MetricSpace W]

private theorem dist_ray_as_angle (r s : Ioi (0 : ℝ)) (z w : Z) :
    dist (ray r z) (ray s w) =
      dist (ray r (0 : ℝ)) (ray s (min Real.pi (dist z w))) := by
  have ha : 0 ≤ min Real.pi (dist z w) := le_min Real.pi_pos.le dist_nonneg
  rw [dist_ray_ray, dist_ray_ray]
  simp only [coneDistance, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ha,
    min_eq_right (min_le_left _ _)]

/-- The distortion on a pair is bounded by its second radius times the angular distortion. -/
theorem abs_dist_mapLink_sub_le (f : Z → W) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ z w, |dist (f z) (f w) - dist z w| ≤ δ) (x y : EuclideanCone Z) :
    |dist (mapLink f x) (mapLink f y) - dist x y| ≤ y.radius * δ := by
  cases x with
  | vertex =>
    change |dist vertex (mapLink f y) - dist vertex y| ≤ _
    simpa only [dist_vertex_left, radius_mapLink, sub_self, abs_zero] using
      mul_nonneg (radius_nonneg y) hδ
  | ray r z =>
    cases y with
    | vertex => simp [mapLink, radius]
    | ray s w =>
      let a := min Real.pi (dist (f z) (f w))
      let b := min Real.pi (dist z w)
      have hab : |a - b| ≤ δ := (abs_min_sub_min_le_max _ _ _ _).trans
        (max_le (by simpa only [sub_self, abs_zero] using hδ) (hf z w))
      change |dist (ray r (f z)) (ray s (f w)) - dist (ray r z) (ray s w)| ≤ s.val * δ
      rw [dist_ray_as_angle r s (f z) (f w), dist_ray_as_angle r s z w]
      calc
        _ ≤ dist (ray s a) (ray s b) := by
          rw [dist_comm (ray r (0 : ℝ)) (ray s a), dist_comm (ray r (0 : ℝ)) (ray s b)]
          exact abs_dist_sub_le _ _ _
        _ ≤ s.val * dist a b := by
          simpa only [dist_ray_ray, sub_self, abs_zero, zero_add] using
            (coneDistance_le_abs_sub_add_mul_dist (x := (s.val, a)) (y := (s.val, b))
              ⟨s.property.le, le_rfl⟩ ⟨s.property.le, le_rfl⟩)
        _ ≤ s.val * δ := mul_le_mul_of_nonneg_left hab s.property.le

omit [MetricSpace Z] in
/-- Density on the link gives density in each concentric sphere without radial loss. -/
theorem exists_mapLink_near (f : Z → W) {δ : ℝ} (hd : ∀ w, ∃ z, dist (f z) w ≤ δ)
    (y : EuclideanCone W) :
    ∃ x, x.radius = y.radius ∧ dist (mapLink f x) y ≤ y.radius * δ := by
  cases y with
  | vertex => exact ⟨vertex, rfl, by simp [mapLink, radius]⟩
  | ray r w =>
    obtain ⟨z, hz⟩ := hd w
    refine ⟨ray r z, rfl, ?_⟩
    change coneDistance (r.val, f z) (r.val, w) ≤ r.val * δ
    exact (by simpa only [sub_self, abs_zero, zero_add] using
      (coneDistance_le_abs_sub_add_mul_dist (x := (r.val, f z)) (y := (r.val, w))
        ⟨r.property.le, le_rfl⟩ ⟨r.property.le, le_rfl⟩) :
      coneDistance (r.val, f z) (r.val, w) ≤ r.val * dist (f z) w).trans
        (mul_le_mul_of_nonneg_left hz r.property.le)

end Metric.EuclideanCone

namespace Metric.SplitCone

variable {k : ℕ} {Z W : Type*} [MetricSpace Z] [MetricSpace W]

/-- The relabeling fixes every horizontal coordinate and every transverse radius. -/
def mapLink (f : Z → W) (x : SplitCone k Z) : SplitCone k W :=
  toLp 2 (x.fst, EuclideanCone.mapLink f x.snd)

@[simp] theorem dist_mapLink_vertex (f : Z → W) (x : SplitCone k Z) :
    dist (mapLink f x) vertex = dist x vertex := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [dist_vertex_sq, mapLink]

/-- The L² product distance changes by at most the change of its transverse distance. -/
private theorem abs_dist_mapLink_le (f : Z → W) (x y : SplitCone k Z) :
    |dist (mapLink f x) (mapLink f y) - dist x y| ≤
      |dist (EuclideanCone.mapLink f x.snd) (EuclideanCone.mapLink f y.snd) -
        dist x.snd y.snd| := by
  let a := dist x.fst y.fst
  let b := dist (EuclideanCone.mapLink f x.snd) (EuclideanCone.mapLink f y.snd)
  let c := dist x.snd y.snd
  let v (t : ℝ) := toLp 2 (a, t)
  let o := toLp 2 ((0 : ℝ), (0 : ℝ))
  have hb : dist (mapLink f x) (mapLink f y) = dist (v b) o := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp [prod_dist_sq_eq_of_L2, v, o, a, b, mapLink]
  have hc : dist x y = dist (v c) o := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp [prod_dist_sq_eq_of_L2, v, o, a, c]
  rw [hb, hc]
  refine (abs_dist_sub_le (v b) (v c) o).trans (le_of_eq ?_)
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  simp [prod_dist_sq_eq_of_L2, v, Real.dist_eq, b, c]

theorem abs_dist_mapLink_sub_le (f : Z → W) {δ : ℝ} (hδ : 0 ≤ δ)
    (hf : ∀ z w, |dist (f z) (f w) - dist z w| ≤ δ) (x y : SplitCone k Z) :
    |dist (mapLink f x) (mapLink f y) - dist x y| ≤ dist y vertex * δ := by
  refine (abs_dist_mapLink_le f x y).trans
    ((EuclideanCone.abs_dist_mapLink_sub_le f hδ hf x.snd y.snd).trans ?_)
  apply mul_le_mul_of_nonneg_right _ hδ
  exact (sq_le_sq₀ (EuclideanCone.radius_nonneg _) dist_nonneg).mp (by
    rw [dist_vertex_sq]; linarith [sq_nonneg ‖y.fst‖])

theorem exists_mapLink_near (f : Z → W) {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ w, ∃ z, dist (f z) w ≤ δ) (y : SplitCone k W) :
    ∃ x, dist x vertex = dist y vertex ∧ dist (mapLink f x) y ≤ dist y vertex * δ := by
  obtain ⟨z, hz, hne⟩ := EuclideanCone.exists_mapLink_near f hd y.snd
  let x : SplitCone k Z := toLp 2 (y.fst, z)
  refine ⟨x, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [dist_vertex_sq, x, hz]), ?_⟩
  have he : dist (mapLink f x) y = dist (EuclideanCone.mapLink f z) y.snd := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simp [prod_dist_sq_eq_of_L2, mapLink, x]
  rw [he]
  refine hne.trans (mul_le_mul_of_nonneg_right ?_ hδ)
  exact (sq_le_sq₀ (EuclideanCone.radius_nonneg _) dist_nonneg).mp (by
    rw [dist_vertex_sq]; linarith [sq_nonneg ‖y.fst‖])

end Metric.SplitCone
