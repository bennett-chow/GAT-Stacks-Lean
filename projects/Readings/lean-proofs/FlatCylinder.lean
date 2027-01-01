/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Lp.ProdLp

/-! # The two limits of flat cylinders

Source: *Ricci Limit Spaces*, section "One family, two limits"
(`riemannian-geometry/ricci-limit-spaces/#cylinders`).

Fix a circumference `c > 0`. The flat cylinder of circumference `c` is the Euclidean plane
`ℝ²` with points identified when they differ by a horizontal translation through a whole
number of turns `k c`, `k ∈ ℤ`. Here it is the type `WithLp 2 (AddCircle c × ℝ)`: the first
coordinate is the angle `θ ∈ ℝ / cℤ`, the second is the height `y ∈ ℝ`. The `WithLp 2` wrapper
gives the Euclidean product distance
`d((θ, y), (θ', y')) = √(‖θ - θ'‖² + (y - y')²)`, where `‖θ - θ'‖` is the distance on the circle,
that is `min_k |x - x' + k c|` for any lifts `x, x'`. This is the distance of the flat
Riemannian metric `dx² + dy²` on the quotient. (Mathlib's plain product `×` would give the sup
distance instead.) The quotient map `proj c` sends `(x, y)` to `([x], y)`; its value at the
origin is the mark.

* `isometry_closedBall` (large circumference). If `c > 4R`, then `proj c` preserves
  distances between points of the closed Euclidean disk of radius `R` about the origin and maps
  this disk onto the closed cylinder ball of radius `R` about the mark. Two points of the disk
  differ horizontally by at most `2R < c/2`, less than half a turn, so changing the lift by a
  full turn can only increase their separation. Hence as `c → ∞` the pointed limit is the plane.
* `abs_dist_sub_dist_height_le` (small circumference). For the height `h(θ, y) = y`,
  `|d(p, q) - |h p - h q|| ≤ c/2` for all points `p, q` of the cylinder. Hence as `c → 0`
  the pointed limit is a line.

Mathlib has no pointed Gromov–Hausdorff convergence, so we state the distance facts that the
page uses rather than the convergence itself.
-/

namespace RicciFlow.Geometry.FlatCylinder

/-- The quotient map from the Euclidean plane `ℝ²` (with the Euclidean distance) to the flat
cylinder of circumference `c`: `(x, y) ↦ ([x], y)`, where `[x] ∈ ℝ / cℤ`. The image of the
origin, `proj c 0`, is the mark of the cylinder. -/
noncomputable def proj (c : ℝ) (p : WithLp 2 (ℝ × ℝ)) : WithLp 2 (AddCircle c × ℝ) :=
  WithLp.toLp 2 ((p.fst : AddCircle c), p.snd)

/-- The cylinder distance between two image points: the horizontal separation is measured on
the circle, `‖[x - x']‖ = min_k |x - x' + k c|`, the vertical one on the line. -/
theorem dist_proj (c : ℝ) (p q : WithLp 2 (ℝ × ℝ)) :
    dist (proj c p) (proj c q) =
      √(‖((p.fst - q.fst : ℝ) : AddCircle c)‖ ^ 2 + (p.snd - q.snd) ^ 2) := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [proj, dist_eq_norm, sq_abs]

/-- The Euclidean distance in the plane, in coordinates. -/
theorem dist_plane (p q : WithLp 2 (ℝ × ℝ)) :
    dist p q = √((p.fst - q.fst) ^ 2 + (p.snd - q.snd) ^ 2) := by
  rw [WithLp.prod_dist_eq_of_L2]
  simp [Real.dist_eq, sq_abs]

/-- The horizontal coordinate of a point is bounded by its Euclidean norm. -/
theorem abs_fst_le_norm (p : WithLp 2 (ℝ × ℝ)) : |p.fst| ≤ ‖p‖ := by
  rw [WithLp.prod_norm_eq_of_L2]
  apply Real.le_sqrt_of_sq_le
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg p.snd]

/-- Every angle `θ ∈ ℝ / cℤ` has a lift `x ∈ ℝ` whose absolute value is the circle norm `‖θ‖`,
namely `x₀ - round (x₀ / c) c` for any lift `x₀`. -/
theorem exists_lift_abs_eq_norm (c : ℝ) (θ : AddCircle c) :
    ∃ x : ℝ, (x : AddCircle c) = θ ∧ |x| = ‖θ‖ := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨x₀ - round (c⁻¹ * x₀) * c, ?_, ?_⟩
  · rw [AddCircle.coe_sub, sub_eq_self, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero]
  · exact (AddCircle.norm_eq c).symm

/-- **Large circumference.** If `c > 4R`, the quotient map `proj c` preserves the distance
between any two points of the closed Euclidean disk of radius `R` about the origin, and it maps
this disk onto the closed cylinder ball of radius `R` about the mark `proj c 0`.

The hypothesis `4R < c` is used once: two points of the disk have horizontal separation at most
`2R`, which is at most half a turn `c/2`, and on that range the circle distance equals the
absolute value (`AddCircle.norm_coe_eq_abs_iff`). For surjectivity, each point of the cylinder
ball has a lift whose horizontal coordinate has absolute value equal to its angle's circle
norm. -/
theorem isometry_closedBall (c R : ℝ) (hcR : 4 * R < c) :
    (∀ p ∈ Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) R,
      ∀ q ∈ Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) R,
        dist (proj c p) (proj c q) = dist p q) ∧
    proj c '' Metric.closedBall 0 R = Metric.closedBall (proj c 0) R := by
  have hiso : ∀ p ∈ Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) R,
      ∀ q ∈ Metric.closedBall (0 : WithLp 2 (ℝ × ℝ)) R,
        dist (proj c p) (proj c q) = dist p q := by
    intro p hp q hq
    rw [Metric.mem_closedBall, dist_zero_right] at hp hq
    have hR : 0 ≤ R := (norm_nonneg p).trans hp
    have hc : 0 < c := by linarith
    have h1 := (abs_fst_le_norm p).trans hp
    have h2 := (abs_fst_le_norm q).trans hq
    have hsep : |p.fst - q.fst| ≤ |c| / 2 := by
      rw [abs_of_pos hc]
      calc |p.fst - q.fst| ≤ |p.fst| + |q.fst| := abs_sub _ _
        _ ≤ c / 2 := by linarith
    rw [dist_proj, dist_plane, (AddCircle.norm_coe_eq_abs_iff c hc.ne').2 hsep, sq_abs]
  refine ⟨hiso, ?_⟩
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hR : 0 ≤ R := Metric.nonempty_closedBall.1 ⟨p, hp⟩
    rw [Metric.mem_closedBall, hiso p hp 0 (Metric.mem_closedBall_self hR)]
    exact hp
  · intro hz
    obtain ⟨x, hx, hxn⟩ := exists_lift_abs_eq_norm c z.fst
    refine ⟨WithLp.toLp 2 (x, z.snd), ?_, ?_⟩
    · rw [Metric.mem_closedBall] at hz ⊢
      rw [WithLp.prod_dist_eq_of_L2] at hz
      rw [dist_plane]
      simpa [proj, Real.dist_eq, sq_abs, ← hxn] using hz
    · simp only [proj, WithLp.toLp_fst, WithLp.toLp_snd, hx]
      rfl

/-- **Small circumference.** On the flat cylinder of circumference `c > 0`, the height
`h(θ, y) = y` changes distances by at most half the circumference:
`|d(p, q) - |h p - h q|| ≤ c/2`.

Write `a = ‖θ_p - θ_q‖` for the circle distance and `b = |y_p - y_q|`. Then
`d(p, q) = √(a² + b²)` lies between `b` and `a + b`, and `a ≤ c/2` because no point of a circle
of circumference `c` is farther than half a turn from another (`AddCircle.norm_le_half_period`,
which needs `c ≠ 0`). -/
theorem abs_dist_sub_dist_height_le (c : ℝ) (hc : 0 < c) (p q : WithLp 2 (AddCircle c × ℝ)) :
    |dist p q - dist p.snd q.snd| ≤ c / 2 := by
  have ha : dist p.fst q.fst ≤ c / 2 := by
    rw [dist_eq_norm]
    simpa [abs_of_pos hc] using AddCircle.norm_le_half_period c (x := p.fst - q.fst) hc.ne'
  have ha0 := dist_nonneg (x := p.fst) (y := q.fst)
  have hb0 := dist_nonneg (x := p.snd) (y := q.snd)
  rw [WithLp.prod_dist_eq_of_L2, abs_le]
  constructor
  · have : dist p.snd q.snd ≤ √(dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    linarith
  · have : √(dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) ≤ dist p.fst q.fst + dist p.snd q.snd :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith

end RicciFlow.Geometry.FlatCylinder
