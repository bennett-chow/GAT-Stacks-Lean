/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # The Euclidean steps of triangle comparison in nonpositive curvature

Source: the lesson "Triangle comparison in nonpositive curvature"
(`/threetheorems/riemannian-geometry/foundations/triangle-comparison/`).

Let `p, q, r` be the vertices of a geodesic triangle in a Hadamard manifold, with side lengths
`a = d(q, r)`, `b = d(p, r)`, `c = d(p, q)` and angles `α, β, γ` at `p, q, r`. The lesson proves

* the **hinge (side) comparison** `a² ≥ b² + c² - 2 b c cos α`, and
* the **angle comparison** `α ≤ ᾱ`, `β ≤ β̄`, `γ ≤ γ̄` and `α + β + γ ≤ π`, where `ᾱ, β̄, γ̄` are
  the angles of the Euclidean triangle with the same side lengths,

with strict inequalities when the curvature is strictly negative and `p, q, r` are distinct points
not all on one geodesic. The noncollinearity hypothesis is needed. Take three successive points at
unit spacing on one geodesic of the hyperbolic plane (curvature `-1`), so `(a, b, c) = (2, 1, 1)`.
The angle at the middle point is `π` and the other two angles are `0`. All three hinge
inequalities are then equalities, and the angle sum is `π`.

The strict results here (`angle_lt_arccos_of_hinge_lt`, `angle_add_angle_add_angle_lt_pi`) take
a strict hinge inequality as a hypothesis. Deriving that strict inequality on the manifold needs
the geometric strictness argument of the lesson (`triangle-comparison/#strict`), which uses
strictly negative curvature together with noncollinearity. That argument is not formalized here.

The curvature enters only through one fact: the inverse exponential map `log_p` does not
increase distances. Everything else is Euclidean, and this file proves that Euclidean part.

1. `hinge_le_sq_of_norm_sub_le`. If `U, V` are vectors in a real inner product space and
   `‖U - V‖ ≤ a`, then `‖U‖² + ‖V‖² - 2‖U‖‖V‖ cos ∠(U, V) ≤ a²`. With `U = log_p r`,
   `V = log_p q` and `a = d(q, r) ≥ ‖U - V‖` this is the hinge comparison.
2. `hinge_strictMonoOn`. For fixed sides `b, c > 0` the squared length
   `b² + c² - 2 b c cos α` of the third side of a Euclidean hinge strictly increases with the
   included angle `α ∈ [0, π]`.
3. `angle_le_arccos_of_hinge_le` and `angle_lt_arccos_of_hinge_lt`. The hinge inequality at a
   vertex gives `α ≤ ᾱ = arccos ((b² + c² - a²) / (2 b c))`, strictly if the hinge inequality is
   strict and `a ≤ b + c`.
4. `arccos_add_arccos_add_arccos_eq_pi`. If `a, b, c > 0` satisfy the three weak triangle
   inequalities, the three comparison angles add up to `π`. We construct the comparison triangle
   in the complex plane and use Mathlib's angle sum.
5. `angle_add_angle_add_angle_le_pi` and `angle_add_angle_add_angle_lt_pi`. Hinge inequalities
   at all three vertices give `α + β + γ ≤ π`, strictly if one of them is strict. The triangle
   inequalities needed in step 4 follow from the hinge inequalities, since `cos ≤ 1`.

The Euclidean law of cosines used throughout is Mathlib's
`InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle`
and its affine form
`EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle`.
-/

namespace RicciFlow.Geometry.Comparison.TriangleEuclidean

open Real
open scoped EuclideanGeometry

/-- **Hinge comparison, vector form.** Let `U, V` be vectors of a real inner product space
with angle `∠(U, V) = InnerProductGeometry.angle U V ∈ [0, π]`, and let `a` be any number with
`‖U - V‖ ≤ a`. Then
`‖U‖² + ‖V‖² - 2 ‖U‖ ‖V‖ cos ∠(U, V) ≤ a²`.
The left side equals `‖U - V‖²` by the law of cosines (the factor `2` is the sum of the two
cross terms `-⟨U, V⟩`), and squaring `0 ≤ ‖U - V‖ ≤ a` gives the bound. On a Hadamard manifold
take `U = log_p r`, `V = log_p q` and `a = d(q, r)`; the hypothesis is that `log_p` does not
increase distances. -/
theorem hinge_le_sq_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V : E) {a : ℝ} (h : ‖U - V‖ ≤ a) :
    ‖U‖ ^ 2 + ‖V‖ ^ 2 - 2 * ‖U‖ * ‖V‖ * Real.cos (InnerProductGeometry.angle U V) ≤ a ^ 2 := by
  have hlaw :=
    InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle
      U V
  have h0 : 0 ≤ ‖U - V‖ := norm_nonneg _
  nlinarith

/-- **The Euclidean hinge opens monotonically.** Fix side lengths `b, c > 0`. The squared length
`b² + c² - 2 b c cos α` of the side opposite the included angle `α` is strictly increasing for
`α ∈ [0, π]`, because `cos` is strictly decreasing there and the coefficient `2 b c` is positive
(this is where `0 < b` and `0 < c` are used). -/
theorem hinge_strictMonoOn {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    StrictMonoOn (fun α : ℝ => b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α) (Set.Icc 0 Real.pi) := by
  intro x hx y hy hxy
  have hcos : Real.cos y < Real.cos x := Real.strictAntiOn_cos hx hy hxy
  have hbc : 0 < 2 * b * c := by positivity
  simp only
  nlinarith

/-- **Angle comparison at one vertex.** Let `b, c > 0` be the sides at a vertex, `a` the
opposite side, and `α ≤ π` the angle. If the hinge inequality
`b² + c² - 2 b c cos α ≤ a²` holds, then `α ≤ ᾱ`, where
`ᾱ = arccos ((b² + c² - a²) / (2 b c))` is the comparison angle (the angle opposite `a` in a
Euclidean triangle with sides `a, b, c`, when that triangle exists).
Dividing by `2 b c > 0` turns the hypothesis into `(b² + c² - a²) / (2 b c) ≤ cos α`, and
`arccos` is decreasing. For `α ∈ [0, π]` we use `arccos (cos α) = α`; this is where `α ≤ π` is
needed. No lower bound on `α` is needed, since `ᾱ ≥ 0`. -/
theorem angle_le_arccos_of_hinge_le {a b c α : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hα : α ≤ Real.pi) (h : b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α ≤ a ^ 2) :
    α ≤ Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) := by
  rcases lt_or_ge α 0 with hneg | hnn
  · exact hneg.le.trans (Real.arccos_nonneg _)
  have hbc : 0 < 2 * b * c := by positivity
  have hx : (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) ≤ Real.cos α := by
    rw [div_le_iff₀ hbc]; linarith
  calc α = Real.arccos (Real.cos α) := (Real.arccos_cos hnn hα).symm
    _ ≤ Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) := Real.arccos_le_arccos hx

/-- **Strict angle comparison at one vertex.** With `0 ≤ a ≤ b + c`, `b, c > 0` and `α ≤ π`, a
strict hinge inequality `b² + c² - 2 b c cos α < a²` gives `α < ᾱ`, with
`ᾱ = arccos ((b² + c² - a²) / (2 b c))`. The hypotheses `0 ≤ a ≤ b + c` give
`(b² + c² - a²) / (2 b c) ≥ -1`, so that `arccos` is strictly decreasing at that point. Without
them the statement fails: for `a > b + c` and `α = π` both sides equal `π`. -/
theorem angle_lt_arccos_of_hinge_lt {a b c α : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hα : α ≤ Real.pi)
    (h : b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α < a ^ 2) :
    α < Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) := by
  rcases lt_or_ge α 0 with hneg | hnn
  · exact hneg.trans_le (Real.arccos_nonneg _)
  have hbc : 0 < 2 * b * c := by positivity
  have hx : (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) < Real.cos α := by
    rw [div_lt_iff₀ hbc]; linarith
  have hx1 : -1 ≤ (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) := by
    rw [le_div_iff₀ hbc]; nlinarith
  calc α = Real.arccos (Real.cos α) := (Real.arccos_cos hnn hα).symm
    _ < Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) :=
      Real.arccos_lt_arccos hx1 hx (Real.cos_le_one α)

/-- In a Euclidean affine space, the angle `∠ p₁ p₂ p₃` at `p₂` of a triangle with
`dist p₁ p₂ = x > 0`, `dist p₃ p₂ = y > 0` and `dist p₁ p₃ = z` is
`arccos ((x² + y² - z²) / (2 x y))`. This is the law of cosines solved for the angle; the
positivity of `x, y` lets us divide. -/
theorem angle_eq_arccos_of_dist {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] {p₁ p₂ p₃ : P} {x y z : ℝ}
    (h₁₂ : dist p₁ p₂ = x) (h₃₂ : dist p₃ p₂ = y) (h₁₃ : dist p₁ p₃ = z)
    (hx : 0 < x) (hy : 0 < y) :
    ∠ p₁ p₂ p₃ = Real.arccos ((x ^ 2 + y ^ 2 - z ^ 2) / (2 * x * y)) := by
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      p₁ p₂ p₃
  rw [h₁₂, h₃₂, h₁₃] at hlaw
  have hxy : 0 < 2 * x * y := by positivity
  have hcos : Real.cos (∠ p₁ p₂ p₃) = (x ^ 2 + y ^ 2 - z ^ 2) / (2 * x * y) := by
    rw [eq_div_iff hxy.ne']; linarith
  rw [← hcos, Real.arccos_cos (EuclideanGeometry.angle_nonneg _ _ _)
    (EuclideanGeometry.angle_le_pi _ _ _)]

/-- The squared distance between two complex numbers is the sum of the squared differences of
their real and imaginary parts. -/
theorem complex_dist_sq (z w : ℂ) : dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- **The comparison angles add up to `π`.** Let `a, b, c > 0` satisfy the weak triangle
inequalities `a ≤ b + c`, `b ≤ a + c`, `c ≤ a + b`. The Euclidean comparison angles
`ᾱ = arccos ((b² + c² - a²) / (2 b c))`, `β̄ = arccos ((a² + c² - b²) / (2 a c))` and
`γ̄ = arccos ((a² + b² - c²) / (2 a b))`, opposite the sides `a, b, c`, satisfy
`ᾱ + β̄ + γ̄ = π`.

Proof. Put `x = (b² + c² - a²) / (2 b c)`. The triangle inequalities give `-1 ≤ x ≤ 1`. In the
complex plane take `A = 0`, `B = c` and `C = b (x + i √(1 - x²))`. Then `|AB| = c`, `|AC| = b`
and `|BC|² = b² + c² - 2 b c x = a²`, so this is a (possibly degenerate) Euclidean triangle with
sides `a, b, c`. By the law of cosines its angles are `ᾱ, β̄, γ̄`, and since `A ≠ B` (as `c > 0`)
Mathlib's angle sum `EuclideanGeometry.angle_add_angle_add_angle_eq_pi` gives `π`. -/
theorem arccos_add_arccos_add_arccos_eq_pi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≤ b + c) (hba : b ≤ a + c) (hca : c ≤ a + b) :
    Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)) +
        Real.arccos ((a ^ 2 + c ^ 2 - b ^ 2) / (2 * a * c)) +
          Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) = Real.pi := by
  set x := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) with hxdef
  have hbc : 0 < 2 * b * c := by positivity
  have hx2 : 2 * b * c * x = b ^ 2 + c ^ 2 - a ^ 2 := by
    rw [hxdef]; field_simp
  have hx1 : x ^ 2 ≤ 1 := by
    have h1 : -1 ≤ x := by rw [hxdef, le_div_iff₀ hbc]; nlinarith
    have h2 : x ≤ 1 := by rw [hxdef, div_le_iff₀ hbc]; nlinarith
    nlinarith
  set s := Real.sqrt (1 - x ^ 2) with hsdef
  have hs : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by linarith)
  let A : ℂ := 0
  let B : ℂ := (c : ℂ)
  let C : ℂ := ⟨b * x, b * s⟩
  have dist_of_sq : ∀ (z w : ℂ) (r : ℝ), 0 ≤ r → dist z w ^ 2 = r ^ 2 → dist z w = r :=
    fun z w r hr h => (sq_eq_sq₀ dist_nonneg hr).1 h
  have hBA : dist B A = c := dist_of_sq _ _ _ hc.le (by
    rw [complex_dist_sq]; simp [A, B])
  have hAB : dist A B = c := by rw [dist_comm]; exact hBA
  have hCA : dist C A = b := dist_of_sq _ _ _ hb.le (by
    rw [complex_dist_sq]; simp only [A, C, Complex.zero_re, Complex.zero_im]
    nlinarith)
  have hAC : dist A C = b := by rw [dist_comm]; exact hCA
  have hBC : dist B C = a := dist_of_sq _ _ _ ha.le (by
    rw [complex_dist_sq]; simp only [B, C, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith)
  have hCB : dist C B = a := by rw [dist_comm]; exact hBC
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi C
    (show A ≠ B from fun h => by rw [h, dist_self] at hAB; exact hc.ne' hAB.symm)
  -- `∠ B A C + ∠ A C B + ∠ C B A = π`
  rw [angle_eq_arccos_of_dist hBA hCA hBC hc hb, angle_eq_arccos_of_dist hAC hBC hAB hb ha,
    angle_eq_arccos_of_dist hCB hAB hCA ha hc] at hsum
  have e1 : (c ^ 2 + b ^ 2 - a ^ 2) / (2 * c * b) = x := by rw [hxdef]; ring_nf
  have e2 : (b ^ 2 + a ^ 2 - c ^ 2) / (2 * b * a) = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
    ring_nf
  rw [e1, e2] at hsum
  linarith

/-- **Angle sum comparison.** Let `a, b, c > 0` be side lengths and `α, β, γ ≤ π` the angles
opposite them, and suppose the three hinge inequalities
`b² + c² - 2 b c cos α ≤ a²`, `a² + c² - 2 a c cos β ≤ b²`, `a² + b² - 2 a b cos γ ≤ c²` hold
(on a Hadamard manifold they follow from the fact that `log` does not increase distances). Then
`α + β + γ ≤ π`.

Each hinge inequality gives `α ≤ ᾱ`, `β ≤ β̄`, `γ ≤ γ̄` (`angle_le_arccos_of_hinge_le`). Since
`cos ≤ 1`, the first hinge inequality also gives `a² ≥ (b - c)²`, i.e. `|b - c| ≤ a`, and the
second gives `|a - c| ≤ b`; so the triangle inequalities hold and `ᾱ + β̄ + γ̄ = π`
(`arccos_add_arccos_add_arccos_eq_pi`). The positivity of `a` is used: for `a = 0`, `b = c = 1`,
`α = 0`, `β = γ = π` all other hypotheses hold and the sum is `2π`. -/
theorem angle_add_angle_add_angle_le_pi {a b c α β γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hα : α ≤ Real.pi) (hβ : β ≤ Real.pi) (hγ : γ ≤ Real.pi)
    (h₁ : b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α ≤ a ^ 2)
    (h₂ : a ^ 2 + c ^ 2 - 2 * a * c * Real.cos β ≤ b ^ 2)
    (h₃ : a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ ≤ c ^ 2) :
    α + β + γ ≤ Real.pi := by
  have hcα := Real.cos_le_one α
  have hcβ := Real.cos_le_one β
  have hbc : 0 < b * c := mul_pos hb hc
  have hac : 0 < a * c := mul_pos ha hc
  -- the triangle inequalities, from `cos ≤ 1` in the first two hinge inequalities
  have t₁ : b ≤ a + c := by nlinarith
  have t₂ : c ≤ a + b := by nlinarith
  have t₃ : a ≤ b + c := by nlinarith
  linarith [angle_le_arccos_of_hinge_le hb hc hα h₁, angle_le_arccos_of_hinge_le ha hc hβ h₂,
    angle_le_arccos_of_hinge_le ha hb hγ h₃,
    arccos_add_arccos_add_arccos_eq_pi ha hb hc t₃ t₁ t₂]

/-- **Strict angle sum comparison.** Under the hypotheses of `angle_add_angle_add_angle_le_pi`,
if the hinge inequality at the vertex with angle `α` is strict,
`b² + c² - 2 b c cos α < a²`, then `α + β + γ < π`. (By relabelling, one strict hinge
inequality at any vertex suffices.) On a manifold with strictly negative curvature the hinge
inequalities are strict when the three vertices are distinct and not all on one geodesic. The
noncollinearity hypothesis cannot be dropped: for three successive points at unit spacing on a
hyperbolic geodesic all three hinges are equalities and the angle sum is `π`. This theorem takes
the strict hinge inequality as input; deriving it needs the geometric strictness argument
(`triangle-comparison/#strict`). The strict step is `angle_lt_arccos_of_hinge_lt`, whose
hypothesis `a ≤ b + c` comes from the second hinge inequality. -/
theorem angle_add_angle_add_angle_lt_pi {a b c α β γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hα : α ≤ Real.pi) (hβ : β ≤ Real.pi) (hγ : γ ≤ Real.pi)
    (h₁ : b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α < a ^ 2)
    (h₂ : a ^ 2 + c ^ 2 - 2 * a * c * Real.cos β ≤ b ^ 2)
    (h₃ : a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ ≤ c ^ 2) :
    α + β + γ < Real.pi := by
  have hcα := Real.cos_le_one α
  have hcβ := Real.cos_le_one β
  have hbc : 0 < b * c := mul_pos hb hc
  have hac : 0 < a * c := mul_pos ha hc
  have t₁ : b ≤ a + c := by nlinarith
  have t₂ : c ≤ a + b := by nlinarith
  have t₃ : a ≤ b + c := by nlinarith
  linarith [angle_lt_arccos_of_hinge_lt ha.le hb hc t₃ hα h₁,
    angle_le_arccos_of_hinge_le ha hc hβ h₂, angle_le_arccos_of_hinge_le ha hb hγ h₃,
    arccos_add_arccos_add_arccos_eq_pi ha hb hc t₃ t₁ t₂]

end RicciFlow.Geometry.Comparison.TriangleEuclidean
