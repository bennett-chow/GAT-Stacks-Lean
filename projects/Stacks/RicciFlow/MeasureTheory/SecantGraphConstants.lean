/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # The explicit geometry of De Giorgi's rectifiability proof

This file checks the elementary geometry used on the page
`geometric-measure-theory/gauss-green.html` ("Perimeter and the Gauss–Green formula",
Chapter 5 §9) in the proof that the reduced boundary `M = ∂*E` of a set of locally finite
perimeter is countably rectifiable. Throughout, `E` is a real inner product space (on the page,
`ℝⁿ`), `e` and `e_p` are unit vectors (on the page `e_p = ν_E(p)` is the measure-theoretic outer
normal at a reduced point `p`), and `perpPart e v = v - ⟪v, e⟫ e` is the orthogonal projection
of `v` onto the hyperplane `e^⊥` (the page's `π`, a linear map).

What is proved here:

* (`#graphs` section) Projection. `⟪π v, e⟫ = 0` and `‖π v‖² = ‖v‖² - ⟪v, e⟫²`. If the vertical
  part is small, `|⟪v, e⟫| ≤ (3/4)‖v‖`, then at least `1 - (3/4)² = 7/16` of `‖v‖²` remains, so
  `(√7/4)‖v‖ ≤ ‖π v‖`; in particular `π v = 0` forces `v = 0`.
* (`#graphs`) Secant estimate. If `‖e_p - e‖ < 1/4` and `|⟪v, e_p⟫| < ‖v‖/2` (the claim of the
  `#together` section, for `v = q - p`), then `|⟪v, e⟫| ≤ |⟪v, e_p⟫| + ‖v‖/4 ≤ (3/4)‖v‖`, and then
  `|⟪v, e⟫| ≤ (3/√7)‖π v‖`, since `(3/4)/(√7/4) = 3/√7`.
* (`#graphs`) Graph form. If every pair `p, q` of a set `S` satisfies the cone condition
  `|⟪q - p, e⟫| ≤ (3/4)‖q - p‖`, then `π` is injective on `S`, `‖π q - π p‖ ≥ (√7/4)‖q - p‖`,
  and the height `⟪p, e⟫` is a `3/√7`-Lipschitz function of `π p`. The cone condition follows on
  a piece where every `e_p` is within `1/4` of `e` and distinct points satisfy the secant claim.
* (`#extend` fold-out) The height extends to a `3/√7`-Lipschitz function `g` on all of `E` with
  `p = π p + g (π p) e` on `S`. The extension is Mathlib's `LipschitzOnWith.extend_real`
  (McShane's infimum formula), which is cited, not reproved.
* (`#together` section; figure `#second-center` in section `#proof`) Second center. If `d = ‖q - p‖`
  and `|⟪q - p, e_p⟫| ≥ d/2`, then every `x` with `‖x - q‖ < d/8` has `|⟪x - p, e_p⟫| > 3d/8` and
  `‖x - p‖ < 2d`, so `B_{d/8}(q) ⊆ F(p, d) = {x ∈ B_{2d}(p) : |⟪x - p, e_p⟫| ≥ d/4}` (with `B_{2d}`
  open). The lower ball bound at radius `d/8` is `(1/2) ω (d/8)^m = ω/(2·8^m) d^m`, the page's
  constant `c = ω_m/(2·8^m)`.
* (`#islands` fold-out) For a small circle of radius `h²/4` centred at height `h` above a line,
  with top point `q` at height `d = h + h²/4`: every point of the open ball `B_{d/8}(q)` has
  height strictly between `7d/8` and `9d/8` (`height_mem_ball` with `⟪q, e⟫ = d`, `r = d/8`);
  these are the infimum and supremum of the height on the ball, and neither is attained.
  Moreover `0 < 7d/8`, `h/2 + h²/16 < 7d/8` and `9d/8 < 2h - h²` when `0 < h < 28/41`. For
  `h > 0` the strict comparison `9d/8 < 2h - h²` holds exactly when `h < 28/41`; at
  `h = 28/41` the two endpoints coincide, yet every point of the open ball still lies below
  the higher circle. Only these height comparisons are
  proved here; that the next circles lie in the slabs below `h/2 + h²/16` and above `2h - h²`,
  and that the circles are disjoint, is the circle chain of `half-space.html` and is not proved
  here. In dimension `m = 1` the circle has length `π h²/2`, which is `< h/8 ≤ (1/2)·2·(d/8)`
  when `0 < h < 1/(4π)`.
* (`#second-center` widget) With `‖q - p‖` as unit the height of `q` is `sin θ` and the lower edge
  of the ball is `sin θ - 1/8`: `0, -1/8` at `θ = 0` and `1/2, 3/8 > 1/4` at `θ = π/6`.

Not proved here: De Giorgi's structure theorem and the Gauss–Green formula themselves (these are
in Ziyang Qin's `DifferentialGeometry` library, `FinitePerimeter/DeGiorgiTheorem.lean` and
`GaussGreenRepresentation.lean`), the measure estimates, the covering by pieces and the
comparison of perimeter with area.
-/

namespace RicciFlow.MeasureTheory.SecantGraphConstants

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The component of `v` perpendicular to `e`: `perpPart e v = v - ⟪v, e⟫ e`. For a unit vector
`e` this is the orthogonal projection `π` of the page onto the hyperplane `e^⊥`; the removed part
`⟪v, e⟫ e` is the vertical displacement, and `⟪v, e⟫` is the signed height. -/
def perpPart (e v : E) : E := v - ⟪v, e⟫_ℝ • e

/-- For a unit vector `e`, the projection `π v` is perpendicular to `e` (uses `‖e‖ = 1`). -/
theorem inner_perpPart_self {e : E} (he : ‖e‖ = 1) (v : E) : ⟪perpPart e v, e⟫_ℝ = 0 := by
  rw [perpPart, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  ring

/-- Pythagoras for the projection: for a unit vector `e`, the squared horizontal displacement is
the squared length minus the squared height, `‖π v‖² = ‖v‖² - ⟪v, e⟫²`. -/
theorem norm_perpPart_sq {e : E} (he : ‖e‖ = 1) (v : E) :
    ‖perpPart e v‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, e⟫_ℝ ^ 2 := by
  rw [perpPart, norm_sub_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs]
  rw [mul_one, sq_abs]
  ring

/-- The projection is linear; we use only `π v - π w = π (v - w)`. No hypothesis on `e`. -/
theorem perpPart_sub (e v w : E) : perpPart e v - perpPart e w = perpPart e (v - w) := by
  simp only [perpPart, inner_sub_left, sub_smul]
  abel

/-- The page's arithmetic: at least `1 - (3/4)² = 7/16` of the squared length remains, and
`7/16 = (√7/4)²`. -/
theorem seven_sixteenths : 1 - (3 / 4 : ℝ) ^ 2 = 7 / 16 ∧ (√7 / 4) ^ 2 = 7 / 16 := by
  refine ⟨by norm_num, ?_⟩
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- If the height of `v` over the unit vector `e` is at most `(3/4)‖v‖`, then the horizontal
displacement keeps at least the fraction `√7/4` of the length: `(√7/4)‖v‖ ≤ ‖π v‖`. This is the
page's `|π(q) - π(p)| ≥ (√7/4)|q - p|` for `v = q - p`. -/
theorem sqrt_seven_div_four_mul_le_norm_perpPart {e v : E} (he : ‖e‖ = 1)
    (hv : |⟪v, e⟫_ℝ| ≤ 3 / 4 * ‖v‖) : √7 / 4 * ‖v‖ ≤ ‖perpPart e v‖ := by
  have hsq := norm_perpPart_sq he v
  have h7 := seven_sixteenths.2
  have hn : 0 ≤ ‖v‖ := norm_nonneg v
  have hh : ⟪v, e⟫_ℝ ^ 2 ≤ (3 / 4 * ‖v‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hle : (√7 / 4 * ‖v‖) ^ 2 ≤ ‖perpPart e v‖ ^ 2 := by
    rw [mul_pow, h7, hsq]
    nlinarith
  exact le_of_sq_le_sq hle (norm_nonneg _)

/-- Under the cone condition `|⟪v, e⟫| ≤ (3/4)‖v‖` (with `‖e‖ = 1`), a vector with zero
projection is zero. Applied to `v = q - p`: points with the same projection agree. -/
theorem eq_zero_of_perpPart_eq_zero {e v : E} (he : ‖e‖ = 1)
    (hv : |⟪v, e⟫_ℝ| ≤ 3 / 4 * ‖v‖) (h0 : perpPart e v = 0) : v = 0 := by
  have h := sqrt_seven_div_four_mul_le_norm_perpPart he hv
  rw [h0, norm_zero] at h
  have hs : 0 < √7 / 4 := by positivity
  have hn : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  exact norm_le_zero_iff.mp hn

/-- The secant estimate. If `‖e' - e‖ < 1/4` then the height of `v` over `e` differs from that
over `e'` by at most `‖v‖/4` (Cauchy–Schwarz for `⟪v, e' - e⟫`); if moreover
`|⟪v, e'⟫| < ‖v‖/2` then `|⟪v, e⟫| ≤ (3/4)‖v‖`. On the page `e' = e_p` and `v = q - p`. No norm
hypothesis on `e` or `e'` is needed. -/
theorem abs_inner_le_secant {e e' v : E} (he : ‖e' - e‖ < 1 / 4)
    (hv : |⟪v, e'⟫_ℝ| < ‖v‖ / 2) :
    |⟪v, e⟫_ℝ| ≤ |⟪v, e'⟫_ℝ| + 1 / 4 * ‖v‖ ∧ |⟪v, e⟫_ℝ| ≤ 3 / 4 * ‖v‖ := by
  have hsplit : ⟪v, e⟫_ℝ = ⟪v, e'⟫_ℝ - ⟪v, e' - e⟫_ℝ := by
    rw [inner_sub_right]; ring
  have hcs : |⟪v, e' - e⟫_ℝ| ≤ 1 / 4 * ‖v‖ := by
    calc |⟪v, e' - e⟫_ℝ| ≤ ‖v‖ * ‖e' - e‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (1 / 4) := mul_le_mul_of_nonneg_left he.le (norm_nonneg v)
      _ = 1 / 4 * ‖v‖ := by ring
  have h1 : |⟪v, e⟫_ℝ| ≤ |⟪v, e'⟫_ℝ| + 1 / 4 * ‖v‖ := by
    rw [hsplit, abs_le]
    have hc := abs_le.mp hcs
    constructor <;> linarith [neg_abs_le ⟪v, e'⟫_ℝ, le_abs_self ⟪v, e'⟫_ℝ]
  exact ⟨h1, by linarith⟩

/-- The ratio of the two estimates: `(3/4)/(√7/4) = 3/√7`. -/
theorem three_quarters_div_sqrt_seven_div_four : (3 / 4 : ℝ) / (√7 / 4) = 3 / √7 := by
  have : (0 : ℝ) < √7 := by positivity
  exact div_div_div_cancel_right₀ (by norm_num) 3 √7

/-- Under the cone condition, the height is controlled by the horizontal displacement:
`|⟪v, e⟫| ≤ (3/√7)‖π v‖` for a unit vector `e`. -/
theorem abs_inner_le_mul_norm_perpPart {e v : E} (he : ‖e‖ = 1)
    (hv : |⟪v, e⟫_ℝ| ≤ 3 / 4 * ‖v‖) : |⟪v, e⟫_ℝ| ≤ 3 / √7 * ‖perpPart e v‖ := by
  have h := sqrt_seven_div_four_mul_le_norm_perpPart he hv
  have hs : 0 < √7 := by positivity
  have hk : 3 / √7 * (√7 / 4) = 3 / 4 := by
    rw [div_mul_div_comm, mul_comm 3 √7, mul_div_mul_left _ _ hs.ne']
  calc |⟪v, e⟫_ℝ| ≤ 3 / 4 * ‖v‖ := hv
    _ = 3 / √7 * (√7 / 4 * ‖v‖) := by rw [← mul_assoc, hk]
    _ ≤ 3 / √7 * ‖perpPart e v‖ := mul_le_mul_of_nonneg_left h (by positivity)

/-- The cone condition on a piece. Let `ν p` be a direction attached to each `p ∈ S` (the page's
`e_p`) with `‖ν p - e‖ < 1/4`, and suppose distinct `p, q ∈ S` satisfy the secant claim
`|⟪q - p, ν p⟫| < ‖q - p‖/2`. Then every pair satisfies `|⟪q - p, e⟫| ≤ (3/4)‖q - p‖`
(trivially when `q = p`). -/
theorem secant_cone_of_near {S : Set E} {e : E} {ν : E → E}
    (hν : ∀ p ∈ S, ‖ν p - e‖ < 1 / 4)
    (hS : ∀ p ∈ S, ∀ q ∈ S, q ≠ p → |⟪q - p, ν p⟫_ℝ| < ‖q - p‖ / 2) :
    ∀ p ∈ S, ∀ q ∈ S, |⟪q - p, e⟫_ℝ| ≤ 3 / 4 * ‖q - p‖ := by
  intro p hp q hq
  by_cases hqp : q = p
  · subst hqp; simp
  · exact (abs_inner_le_secant (hν p hp) (hS p hp q hq hqp)).2

/-- The graph form. If the unit vector `e` and the set `S` satisfy the cone condition
`|⟪q - p, e⟫| ≤ (3/4)‖q - p‖` for all `p, q ∈ S`, then (i) projections stay apart,
`(√7/4)‖q - p‖ ≤ ‖π q - π p‖`; (ii) `π` is injective on `S`, so the height is a function of the
projection; (iii) that height function is `3/√7`-Lipschitz,
`|⟪q, e⟫ - ⟪p, e⟫| ≤ (3/√7)‖π q - π p‖`. -/
theorem secant_graph {S : Set E} {e : E} (he : ‖e‖ = 1)
    (hS : ∀ p ∈ S, ∀ q ∈ S, |⟪q - p, e⟫_ℝ| ≤ 3 / 4 * ‖q - p‖) :
    (∀ p ∈ S, ∀ q ∈ S, √7 / 4 * ‖q - p‖ ≤ ‖perpPart e q - perpPart e p‖) ∧
      Set.InjOn (perpPart e) S ∧
      ∀ p ∈ S, ∀ q ∈ S, |⟪q, e⟫_ℝ - ⟪p, e⟫_ℝ| ≤ 3 / √7 * ‖perpPart e q - perpPart e p‖ := by
  refine ⟨fun p hp q hq => ?_, fun p hp q hq hpq => ?_, fun p hp q hq => ?_⟩
  · rw [perpPart_sub]
    exact sqrt_seven_div_four_mul_le_norm_perpPart he (hS p hp q hq)
  · have h0 : perpPart e (q - p) = 0 := by rw [← perpPart_sub, hpq, sub_self]
    have := eq_zero_of_perpPart_eq_zero he (hS p hp q hq) h0
    exact (sub_eq_zero.mp this).symm
  · rw [perpPart_sub, ← inner_sub_left]
    exact abs_inner_le_mul_norm_perpPart he (hS p hp q hq)

/-- The `#extend` fold-out. Under the cone condition, the height extends from `π(S)` to a
`3/√7`-Lipschitz function `g` on all of `E` (in particular on `e^⊥`), and each `p ∈ S` lies on its
graph: `g (π p) = ⟪p, e⟫` and `p = π p + g (π p) e`. The extension is McShane's, taken from
Mathlib's `LipschitzOnWith.extend_real`; no measurability of `S` is needed. -/
theorem exists_lipschitz_height {S : Set E} {e : E} (he : ‖e‖ = 1)
    (hS : ∀ p ∈ S, ∀ q ∈ S, |⟪q - p, e⟫_ℝ| ≤ 3 / 4 * ‖q - p‖) :
    ∃ g : E → ℝ, LipschitzWith (Real.toNNReal (3 / √7)) g ∧
      ∀ p ∈ S, g (perpPart e p) = ⟪p, e⟫_ℝ ∧ perpPart e p + g (perpPart e p) • e = p := by
  obtain ⟨-, hinj, hlip⟩ := secant_graph he hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨fun _ => 0, LipschitzWith.const' 0, fun p hp => absurd hp (Set.notMem_empty p)⟩
  have : Nonempty E := ⟨p₀⟩
  set f : E → ℝ := fun y => ⟪Function.invFunOn (perpPart e) S y, e⟫_ℝ with hf
  have hleft : ∀ p ∈ S, Function.invFunOn (perpPart e) S (perpPart e p) = p :=
    fun p hp => hinj.leftInvOn_invFunOn hp
  have hfS : ∀ p ∈ S, f (perpPart e p) = ⟪p, e⟫_ℝ := fun p hp => by
    simp only [hf, hleft p hp]
  have hL : LipschitzOnWith (Real.toNNReal (3 / √7)) f (perpPart e '' S) := by
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨q, hq, rfl⟩ := hy'
    rw [hfS p hp, hfS q hq, Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact hlip q hq p hp
  obtain ⟨g, hg, hEq⟩ := hL.extend_real
  refine ⟨g, hg, fun p hp => ?_⟩
  have hgp : g (perpPart e p) = ⟪p, e⟫_ℝ := by
    rw [← hEq (Set.mem_image_of_mem _ hp), hfS p hp]
  exact ⟨hgp, by rw [hgp, perpPart, sub_add_cancel]⟩

/-- Heights in a ball: for a unit vector `e`, every `x` in the open ball of radius `r` about `q`
has height strictly between `⟪q, e⟫ - r` and `⟪q, e⟫ + r`. This is the bracket of the
`#second-center` widget and the slab argument of the `#islands` fold-out. -/
theorem height_mem_ball {e q x : E} {r : ℝ} (he : ‖e‖ = 1) (hx : x ∈ Metric.ball q r) :
    ⟪q, e⟫_ℝ - r < ⟪x, e⟫_ℝ ∧ ⟪x, e⟫_ℝ < ⟪q, e⟫_ℝ + r := by
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h := abs_real_inner_le_norm (x - q) e
  rw [he, mul_one, inner_sub_left] at h
  have hlt := abs_lt.mp (lt_of_le_of_lt h hx)
  constructor <;> linarith [hlt.1, hlt.2]

/-- The second center (`#together` section). Let `e` be a unit vector (the page's `e_p`),
`d = ‖q - p‖`, and suppose the secant claim fails: `d/2 ≤ |⟪q - p, e⟫|`. Then every `x` with
`‖x - q‖ < d/8` satisfies `|⟪x - p, e⟫| > 3d/8` (from `d/2 - ‖x - q‖`) and `‖x - p‖ < 2d` (from
`d + ‖x - q‖ < 9d/8`). -/
theorem second_center {p q x e : E} {d : ℝ} (he : ‖e‖ = 1) (hd : ‖q - p‖ = d)
    (hq : d / 2 ≤ |⟪q - p, e⟫_ℝ|) (hx : ‖x - q‖ < d / 8) :
    3 * d / 8 < |⟪x - p, e⟫_ℝ| ∧ ‖x - p‖ < 2 * d := by
  have hd0 : 0 < d := by linarith [norm_nonneg (x - q)]
  have hsplit : x - p = (q - p) + (x - q) := by abel
  have hcs : |⟪x - q, e⟫_ℝ| ≤ ‖x - q‖ := by
    simpa [he] using abs_real_inner_le_norm (x - q) e
  constructor
  · rw [hsplit, inner_add_left]
    have := abs_sub_abs_le_abs_sub ⟪q - p, e⟫_ℝ (-⟪x - q, e⟫_ℝ)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  · rw [hsplit]
    have := norm_add_le (q - p) (x - q)
    rw [hd] at this
    linarith

/-- The ball about the second center lies in the far set:
`B_{d/8}(q) ⊆ F(p, d) = {x : ‖x - p‖ < 2d, |⟪x - p, e⟫| ≥ d/4}` when `‖e‖ = 1`, `d = ‖q - p‖` and
`d/2 ≤ |⟪q - p, e⟫|`. -/
theorem ball_subset_far_set {p q e : E} {d : ℝ} (he : ‖e‖ = 1) (hd : ‖q - p‖ = d)
    (hq : d / 2 ≤ |⟪q - p, e⟫_ℝ|) :
    Metric.ball q (d / 8) ⊆ {x | ‖x - p‖ < 2 * d ∧ d / 4 ≤ |⟪x - p, e⟫_ℝ|} := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hd0 : 0 < d := by linarith [norm_nonneg (x - q)]
  obtain ⟨h1, h2⟩ := second_center he hd hq hx
  exact ⟨h2, by linarith⟩

/-- The constant of the lower ball bound at radius `d/8`:
`(1/2) ω (d/8)^m = (ω / (2·8^m)) d^m`, i.e. `c = ω_m/(2·8^m)` on the page (`ω` is the volume of
the unit `m`-ball there; the identity holds for every real `ω`). -/
theorem half_ball_mass (ω d : ℝ) (m : ℕ) :
    1 / 2 * ω * (d / 8) ^ m = ω / (2 * 8 ^ m) * d ^ m := by
  rw [div_pow]
  field_simp

/-- The island heights. Let `d = h + h²/4` be the height of the top point of the circle of
radius `h²/4` centred at height `h`, with `0 < h < 28/41`. Every point of the open ball of
radius `d/8` about the top point has height strictly between `7d/8` and `9d/8`
(`height_mem_ball`); these are the infimum and supremum, and neither is attained. This theorem
proves the endpoint comparisons: `7d/8 > 0` (above the line), `7d/8` exceeds the top
`h/2 + h²/16` of the next lower circle (centre `h/2`, radius `h²/16`), and `9d/8` is below the
bottom `2h - h²` of the next higher circle (centre `2h`, radius `h²`). The page uses
`h = 2^{-j}` "for small h"; the bound `h < 28/41` is ours and is sharp for the strict
comparison `9d/8 < 2h - h²` (`island_upper_iff`). -/
theorem island_heights {h d : ℝ} (h0 : 0 < h) (h1 : h < 28 / 41) (hd : d = h + h ^ 2 / 4) :
    0 < 7 * d / 8 ∧ h / 2 + h ^ 2 / 16 < 7 * d / 8 ∧ 9 * d / 8 < 2 * h - h ^ 2 := by
  subst hd
  refine ⟨by nlinarith [sq_nonneg h], by nlinarith [sq_nonneg h],
    by nlinarith [mul_pos h0 (sub_pos.mpr h1)]⟩

/-- The upper island comparison is sharp: for `h > 0` and `d = h + h²/4`,
`9d/8 < 2h - h²` exactly when `h < 28/41` (it reads `41h²/32 < 7h/8`). At `h = 28/41` the
endpoints coincide; since the supremum `9d/8` is not attained on the open ball, every point
of the ball still lies below the higher circle there. -/
theorem island_upper_iff {h d : ℝ} (h0 : 0 < h) (hd : d = h + h ^ 2 / 4) :
    9 * d / 8 < 2 * h - h ^ 2 ↔ h < 28 / 41 := by
  subst hd
  constructor
  · intro H; nlinarith
  · intro H; nlinarith [mul_pos h0 (sub_pos.mpr H)]

/-- The islands are too short. The circle of radius `h²/4` has length `2π(h²/4) = π h²/2`; for
`0 < h < 1/(4π)` this is `< h/8`, while in dimension `m = 1` (`ω₁ = 2`) the lower ball bound at
radius `d/8` with `d = h + h²/4` is `(1/2)·2·(d/8) ≥ h/8`. -/
theorem island_too_short {h d : ℝ} (h0 : 0 < h) (hπ : h < 1 / (4 * Real.pi))
    (hd : d = h + h ^ 2 / 4) :
    2 * Real.pi * (h ^ 2 / 4) = Real.pi * h ^ 2 / 2 ∧ Real.pi * h ^ 2 / 2 < h / 8 ∧
      h / 8 ≤ 1 / 2 * 2 * (d / 8) := by
  subst hd
  have hp : 0 < Real.pi := Real.pi_pos
  have hπh : Real.pi * h < 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at hπ
    linarith
  refine ⟨by ring, by nlinarith [mul_lt_mul_of_pos_right hπh h0], by nlinarith [sq_nonneg h]⟩

/-- The `#second-center` widget, with `‖q - p‖` as unit: the height of `q` is `sin θ` and the
lower edge of the ball of radius `1/8` is `sin θ - 1/8`. At `θ = 0` these are `0` and `-1/8`; at
`θ = π/6` (30°) they are `1/2` and `3/8`, and `3/8 > 1/4`: the whole ball lies above the strip
of half-width `1/4`. -/
theorem widget_heights :
    Real.sin 0 = 0 ∧ Real.sin 0 - 1 / 8 = -(1 / 8 : ℝ) ∧
      Real.sin (Real.pi / 6) = 1 / 2 ∧ Real.sin (Real.pi / 6) - 1 / 8 = 3 / 8 ∧
      1 / 4 < Real.sin (Real.pi / 6) - 1 / 8 := by
  rw [Real.sin_zero, Real.sin_pi_div_six]
  norm_num

end RicciFlow.MeasureTheory.SecantGraphConstants
