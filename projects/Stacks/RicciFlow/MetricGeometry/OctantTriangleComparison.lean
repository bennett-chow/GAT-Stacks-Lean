/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The octant triangle on the unit sphere passes the comparison test for curvature `≥ 0`

Source page: `metric-geometry/alexandrov-spaces/` ("Alexandrov Spaces"), the sections
`#comparison` (the triangle comparison defining curvature bounded below by zero) and `#sphere`
("Three midpoints on a sphere").

**The triangle.** On the unit sphere in `ℝ³` take the vertices `e₁, e₂, e₃`. The great-circle
distance of unit vectors is `d(x, y) = arccos ⟨x, y⟩` (`sphereDist`). From `e₁` the side towards
`e₂` is `s ↦ (cos s, sin s, 0)` (`sideX`) and the side towards `e₃` is `t ↦ (cos t, 0, sin t)`
(`sideY`), for `0 ≤ s, t ≤ π/2`. These are unit vectors (`norm_side`), and `sideX s`, `sideY s`
lie at distance `s` from the vertex `e₁ = sideX 0 = sideY 0` for `0 ≤ s ≤ π` (`sphereDist_vertex`).
So each side has length `π/2` and the points are matched by distance from the vertex, as the
page's definition requires. Their distance is `arccos (cos s cos t)` (`sphereDist_sides`).

**The comparison triangle.** All three sides have length `π/2`, so the Euclidean comparison
triangle is equilateral and its angle at the vertex is `π/3`. Put its vertex at `0`, the first
side along the `x`-axis (`partnerX s = (s, 0)`) and the second in the direction
`(1/2, √3/2)` (`partnerY t`). By the law of cosines with `cos(π/3) = 1/2`, the partners are at
distance `√(s² + t² - st)` (`dist_partner`).

**Result (`comparison`).** For `0 ≤ s, t ≤ π/2`, `√(s² + t² - st) ≤ arccos (cos s cos t)`: the
spherical distance is at least the distance of the Euclidean partners. Proof: say `t ≤ s`. Then
`s² + t² - st ≤ s²` because `t(t - s) ≤ 0`, so the partner distance is at most `s`. On the other
hand `0 ≤ cos s` and `cos t ≤ 1` give `cos s cos t ≤ cos s`, and `arccos` is antitone, so
`arccos (cos s cos t) ≥ arccos (cos s) = s`. The case `s ≤ t` is the same with `t` in place of
`s`. Equality holds for instance at `s = t = 0` and `s = t = π/2`.

**Midpoints (`midpoints`, the page's `#sphere`).** At `s = t = π/4` the points are the unit
vectors in the directions `(1, 1, 0)` and `(1, 0, 1)`; their inner product is `1/2`, so their
spherical distance is `π/3`, while the Euclidean partners are at distance `π/4 < π/3`.

Not proved here: the other pairs of sides (they follow from the coordinate symmetries of the
triangle, which are not formalized), the general definition of an Alexandrov space, and
Toponogov's theorem.
-/

namespace RicciFlow.MetricGeometry.OctantTriangleComparison

/-- The point at arc length `s` from the vertex `e₁` along the great circle towards `e₂`:
`(cos s, sin s, 0)`. For `0 ≤ s ≤ π/2` it runs over the side `e₁e₂` of the octant triangle. -/
noncomputable def sideX (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos s, Real.sin s, 0]

/-- The point at arc length `t` from `e₁` along the great circle towards `e₃`:
`(cos t, 0, sin t)`. -/
noncomputable def sideY (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[Real.cos t, 0, Real.sin t]

/-- The great-circle distance `arccos ⟨x, y⟩` between two unit vectors. -/
noncomputable def sphereDist (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The Euclidean partner of `sideX s` in the comparison triangle: the comparison triangle of
the octant triangle is equilateral with side `π/2`, so its angle at the vertex `0` is `π/3`; the
first side runs along the `x`-axis. -/
def partnerX (s : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[s, 0]

/-- The Euclidean partner of `sideY t`: the point at distance `t` from `0` in the direction
`(cos(π/3), sin(π/3)) = (1/2, √3/2)`. -/
noncomputable def partnerY (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[t / 2, t * Real.sqrt 3 / 2]

lemma inner_sideX_sideY (s t : ℝ) : inner ℝ (sideX s) (sideY t) = Real.cos s * Real.cos t := by
  simp [sideX, sideY, PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma inner_sideX_sideX (s t : ℝ) :
    inner ℝ (sideX s) (sideX t) = Real.cos s * Real.cos t + Real.sin s * Real.sin t := by
  simp [sideX, PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma inner_sideY_sideY (s t : ℝ) :
    inner ℝ (sideY s) (sideY t) = Real.cos s * Real.cos t + Real.sin s * Real.sin t := by
  simp [sideY, PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Both sides consist of unit vectors: `cos² s + sin² s = 1`. -/
theorem norm_side : ∀ s : ℝ, ‖sideX s‖ = 1 ∧ ‖sideY s‖ = 1 := by
  intro s
  constructor
  · rw [norm_eq_sqrt_real_inner, inner_sideX_sideX, ← sq, ← sq, Real.cos_sq_add_sin_sq,
      Real.sqrt_one]
  · rw [norm_eq_sqrt_real_inner, inner_sideY_sideY, ← sq, ← sq, Real.cos_sq_add_sin_sq,
      Real.sqrt_one]

/-- The spherical distance of the points at arc lengths `s` and `t` from `e₁` on the two sides is
`arccos (cos s cos t)` (the spherical law of cosines with a right angle at `e₁`). -/
theorem sphereDist_sides : ∀ s t : ℝ,
    sphereDist (sideX s) (sideY t) = Real.arccos (Real.cos s * Real.cos t) := by
  intro s t
  rw [sphereDist, inner_sideX_sideY]

/-- The parametrizations are by arc length from the vertex `e₁ = sideX 0 = sideY 0`: for
`0 ≤ s ≤ π`, `d(e₁, sideX s) = d(e₁, sideY s) = s`. -/
theorem sphereDist_vertex : ∀ s : ℝ, 0 ≤ s → s ≤ Real.pi →
    sphereDist (sideX 0) (sideX s) = s ∧ sphereDist (sideY 0) (sideY s) = s := by
  intro s h0 hπ
  refine ⟨?_, ?_⟩
  · rw [sphereDist, inner_sideX_sideX]
    simp [Real.arccos_cos h0 hπ]
  · rw [sphereDist, inner_sideY_sideY]
    simp [Real.arccos_cos h0 hπ]

/-- The Euclidean partners are at distance `√(s² + t² - st)`: the law of cosines in the
equilateral comparison triangle, whose angle at the vertex is `π/3`. -/
theorem dist_partner : ∀ s t : ℝ,
    dist (partnerX s) (partnerY t) = Real.sqrt (s ^ 2 + t ^ 2 - s * t) := by
  intro s t
  rw [EuclideanSpace.dist_eq]
  congr 1
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [partnerX, partnerY, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  linear_combination (t ^ 2 / 4) * h3

/-- The key scalar inequality: for `0 ≤ t ≤ s ≤ π/2`, `√(s² + t² - st) ≤ arccos (cos s cos t)`.
The left side is at most `s`, and the right side is at least `arccos (cos s) = s` because
`cos s cos t ≤ cos s` (using `cos s ≥ 0` and `cos t ≤ 1`) and `arccos` is antitone. -/
lemma sqrt_le_arccos {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ Real.pi / 2) (ht0 : 0 ≤ t)
    (hts : t ≤ s) :
    Real.sqrt (s ^ 2 + t ^ 2 - s * t) ≤ Real.arccos (Real.cos s * Real.cos t) := by
  have hcs : 0 ≤ Real.cos s :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hs1⟩
  have hmul : Real.cos s * Real.cos t ≤ Real.cos s :=
    mul_le_of_le_one_right hcs (Real.cos_le_one t)
  have h1 : Real.sqrt (s ^ 2 + t ^ 2 - s * t) ≤ s := by
    rw [Real.sqrt_le_left hs0]
    nlinarith
  calc Real.sqrt (s ^ 2 + t ^ 2 - s * t) ≤ s := h1
    _ = Real.arccos (Real.cos s) := (Real.arccos_cos hs0 (by linarith [Real.pi_pos])).symm
    _ ≤ Real.arccos (Real.cos s * Real.cos t) := Real.arccos_le_arccos hmul

/-- **Comparison for curvature `≥ 0` on the octant triangle.** For points at arc lengths
`0 ≤ s, t ≤ π/2` from the common vertex on two sides, the spherical distance is at least the
distance of their partners in the equilateral Euclidean comparison triangle. -/
theorem comparison : ∀ s t : ℝ, 0 ≤ s → s ≤ Real.pi / 2 → 0 ≤ t → t ≤ Real.pi / 2 →
    dist (partnerX s) (partnerY t) ≤ sphereDist (sideX s) (sideY t) := by
  intro s t hs0 hs1 ht0 ht1
  rw [dist_partner, sphereDist_sides]
  rcases le_total t s with hts | hst
  · exact sqrt_le_arccos hs0 hs1 ht0 hts
  · have h := sqrt_le_arccos ht0 ht1 hs0 hst
    rwa [mul_comm (Real.cos t), show t ^ 2 + s ^ 2 - t * s = s ^ 2 + t ^ 2 - s * t by ring] at h

/-- **The page's three midpoints.** The midpoints `(1, 1, 0)/√2` and `(1, 0, 1)/√2` of two sides
have inner product `1/2`, so spherical distance `π/3`; their Euclidean partners are at distance
`π/4`, which is smaller. -/
theorem midpoints :
    sphereDist (sideX (Real.pi / 4)) (sideY (Real.pi / 4)) = Real.pi / 3 ∧
      dist (partnerX (Real.pi / 4)) (partnerY (Real.pi / 4)) = Real.pi / 4 ∧
      Real.pi / 4 < Real.pi / 3 := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, by linarith⟩
  · rw [sphereDist_sides, Real.cos_pi_div_four]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; nlinarith
    rw [this, Real.arccos_cos (by linarith) (by linarith)]
  · rw [dist_partner]
    rw [show (Real.pi / 4) ^ 2 + (Real.pi / 4) ^ 2 - Real.pi / 4 * (Real.pi / 4) =
      (Real.pi / 4) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)

end RicciFlow.MetricGeometry.OctantTriangleComparison
