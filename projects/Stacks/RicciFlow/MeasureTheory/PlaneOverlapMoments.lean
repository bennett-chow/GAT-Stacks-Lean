/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Moments and distances behind the comparison of two planes on one ball

Source: `/geometric-measure-theory/plane-overlap.html` ("Comparing planes on the same ball",
Geometric Measure Theory, Chapter 12). The page compares two affine `m`-planes `P` and `P'`
that both have small height excess on the unit ball. It tests the vector-valued affine function
`F(y) = o + (y, 0) - Π_{P'}(o + (y, 0))` against the varifold measure and needs a lower bound for
the integral of the square of an affine function. This file proves the explicit steps of that
argument. The compactness argument, the varifold hypotheses and the final plane comparison are
not formalized here.

* Line moment (fold-out `#calculation`). For `s > 0`,
  `(1 / 2s) ∫_{-s}^{s} (b + u t)² dt = b² + u² s² / 3`
  (`line_meanSquare`). For `b = 0` the root mean square is `|u| s / √3`
  (`line_rms_through_zero`), so a fixed slope becomes invisible on short intervals. For every
  `s` the root mean square is at least `|b|` (`abs_intercept_le_line_rms`).
* Radial moment (fold-out `#proof`). On `E = EuclideanSpace ℝ (Fin m)` with Lebesgue measure and
  `ω_m` the volume of the unit ball, `∫_{B_t(0)} |y|² dy = m ω_m t^{m+2} / (m + 2)` for `t ≥ 0`
  (`integral_ball_norm_sq`), by polar coordinates. The per-coordinate value
  `∫_{B_t} y_i² = ω_m t^{m+2} / (m + 2)` and the vanishing of the odd and mixed terms by
  reflection are used on the page but are not proved here.
* Coefficient algebra (figure `#bound`, fold-out `#proof`). With
  `c_m = ω_m 4^{-m} / (32 (m + 2))` (`coeffConst`): the value `ω_m t^{m+2}/(m+2)` at `t = 1/4`
  equals `ω_m 4^{-m} / (16 (m + 2))` (`quarter_disk_moment`), which is `2 c_m`
  (`quarter_disk_slope_coeff`); and for `ω_m ≥ 0`,
  `2 c_m (b² + U) ≤ ω_m 4^{-m} (b² + U / (16 (m + 2)))` for all real `b` and `U`
  (`two_coeffConst_le_quarter_disk`). Summing the scalar bounds over the components of
  `F(y) = b + U y` gives `c (|b|² + |U|_F²) ≤ ∫ |F|²` (`vector_coeff_sum_le`, and the integral
  form `vector_coeff_integral_le`).
* Nearest-point triangle step (section `#slope`). For any nearest-point map `π` onto a set,
  `dist(a, π a) ≤ dist(x, a) + dist(x, π x)` (`dist_foot_le`). For closed affine subspaces
  `P, P'` of a Euclidean affine space, `dist(Π_P x, P') ≤ dist(x, P) + dist(x, P')`
  (`infDist_orthogonalProjection_le`). The minimality used is Mathlib's
  `EuclideanGeometry.dist_orthogonalProjection_eq_infDist` (for linear subspaces the
  corresponding statement is `Submodule.starProjection_minimal`).
* Operator norm and Frobenius norm (section `#slope`). For a real matrix `A` and a vector `v`,
  `|A v|² ≤ |A|_F² |v|²`, written as sums (`sum_sq_mulVec_le`).

Not proved here: the trace identity `|DΠ_P - DΠ_{P'}|_F² = 2 |U|_F²` used in section `#slope`.
The trace identity (fold-out `#trace` of `/geometric-measure-theory/tilt-bound.html`) is a
separate input to the plane comparison.
-/

namespace RicciFlow.MeasureTheory.PlaneOverlapMoments

open _root_.MeasureTheory

/-! ## The one-dimensional moment -/

/-- **Mean square of a line** (`plane-overlap.html#calculation`). For the affine function
`t ↦ b + u t` on `(-s, s)` with `s > 0`, the average of its square is `b² + u² s² / 3`: the
mixed term `2 b u t` is odd and integrates to zero, and `∫_{-s}^{s} t² dt = 2 s³ / 3`. The
hypothesis `0 < s` is used to divide by `2 s`. -/
theorem line_meanSquare (b u s : ℝ) (hs : 0 < s) :
    1 / (2 * s) * (∫ t in -s..s, (b + u * t) ^ 2) = b ^ 2 + u ^ 2 * s ^ 2 / 3 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => b ^ 2 * t + b * u * t ^ 2 + u ^ 2 / 3 * t ^ 3)
      ((b + u * t) ^ 2) t := by
    intro t
    have h := (((hasDerivAt_id' t).const_mul (b ^ 2)).add
      ((hasDerivAt_pow 2 t).const_mul (b * u))).add ((hasDerivAt_pow 3 t).const_mul (u ^ 2 / 3))
    convert h using 1
    norm_num
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (b + u * t) ^ 2) volume (-s) s :=
    (by fun_prop : Continuous fun t : ℝ => (b + u * t) ^ 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hint]
  field_simp
  ring

/-- **A fixed slope is invisible on short intervals** (`plane-overlap.html#calculation`). For the
line `t ↦ u t` through zero on `(-s, s)`, `s > 0`, the root mean square is `|u| s / √3`. It tends
to zero with `s` although the slope `u` is fixed. -/
theorem line_rms_through_zero (u s : ℝ) (hs : 0 < s) :
    Real.sqrt (1 / (2 * s) * (∫ t in -s..s, (u * t) ^ 2)) = |u| * s / Real.sqrt 3 := by
  have h := line_meanSquare 0 u s hs
  simp only [zero_add] at h
  rw [h, show (0 : ℝ) ^ 2 + u ^ 2 * s ^ 2 / 3 = (|u| * s / Real.sqrt 3) ^ 2 by
    rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring]
  exact Real.sqrt_sq (div_nonneg (mul_nonneg (abs_nonneg u) hs.le) (Real.sqrt_nonneg 3))

/-- **The intercept is always visible** (`plane-overlap.html#calculation`). For `s > 0` the root
mean square of `t ↦ b + u t` on `(-s, s)` is at least `|b|`, whatever the slope `u`, because the
mean square is `b² + u² s² / 3 ≥ b²`. -/
theorem abs_intercept_le_line_rms (b u s : ℝ) (hs : 0 < s) :
    |b| ≤ Real.sqrt (1 / (2 * s) * (∫ t in -s..s, (b + u * t) ^ 2)) := by
  rw [line_meanSquare b u s hs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-! ## The radial moment of a ball -/

/-- **Second moment of a Euclidean ball** (`plane-overlap.html#proof`). In
`EuclideanSpace ℝ (Fin m)` with Lebesgue measure, for every radius `t ≥ 0`,
`∫_{B_t(0)} |y|² dy = m ω_m t^{m+2} / (m + 2)`, where `ω_m` is the volume of the unit ball.
This is polar coordinates: `m ω_m ∫_0^t r^{m-1} r² dr`. The hypothesis `0 ≤ t` is used to write
the radial integral over `(0, t)` as an interval integral. For `m = 0` both sides are zero. -/
theorem integral_ball_norm_sq (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin m)) t, ‖y‖ ^ 2) =
      m * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        t ^ (m + 2) / (m + 2) := by
  rcases m with _ | k
  · have h0 : ∀ y : EuclideanSpace ℝ (Fin 0), ‖y‖ = 0 := fun y => by
      rw [Subsingleton.elim y 0, norm_zero]
    simp [h0]
  have : Nontrivial (EuclideanSpace ℝ (Fin (k + 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hind : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (k + 1))) t, ‖y‖ ^ 2) =
      ∫ y : EuclideanSpace ℝ (Fin (k + 1)), (Set.Iio t).indicator (fun r : ℝ => r ^ 2) ‖y‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext y
    by_cases hy : ‖y‖ < t <;> simp [hy]
  rw [hind, integral_fun_norm_addHaar volume ((Set.Iio t).indicator fun r : ℝ => r ^ 2),
    finrank_euclideanSpace_fin]
  have h1 : ∀ y : ℝ, y ^ (k + 1 - 1) • (Set.Iio t).indicator (fun r : ℝ => r ^ 2) y =
      (Set.Iio t).indicator (fun r : ℝ => r ^ (k + 2)) y := by
    intro y
    by_cases hy : y < t <;> simp [hy, ← pow_add]
  simp_rw [h1]
  rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht, integral_pow,
    zero_pow (n := k + 2 + 1) (by omega), sub_zero]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  field_simp
  ring

/-! ## The coefficient algebra on the quarter disk -/

/-- The constant `c_m = ω 4^{-m} / (32 (m + 2))` of `plane-overlap.html#bound`, as a function of
the dimension `m` and of the unit-ball volume `ω` (on the page `ω = ω_m`). -/
noncomputable def coeffConst (m : ℕ) (ω : ℝ) : ℝ :=
  ω * (4 : ℝ) ^ (-(m : ℤ)) / (32 * (m + 2))

/-- The defining formula of `coeffConst`. -/
theorem coeffConst_eq (m : ℕ) (ω : ℝ) :
    coeffConst m ω = ω * (4 : ℝ) ^ (-(m : ℤ)) / (32 * (m + 2)) :=
  rfl

/-- **The coordinate moment at radius `1/4`** (`plane-overlap.html#proof`). The value
`ω t^{m+2} / (m + 2)` at `t = 1/4` equals `ω 4^{-m} / (16 (m + 2))`. On the page this is the
coefficient of each `u_i²` in the integral of `(b + u · y)²` over the disk of radius `1/4`; the
per-coordinate integral itself is not proved here. -/
theorem quarter_disk_moment (m : ℕ) (ω : ℝ) :
    ω * (1 / 4 : ℝ) ^ (m + 2) / (m + 2) = ω * (4 : ℝ) ^ (-(m : ℤ)) / (16 * (m + 2)) := by
  rw [zpow_neg, zpow_natCast, div_pow, one_pow, pow_add]
  field_simp
  ring

/-- **The slope coefficient equals `2 c_m`** (`plane-overlap.html#bound`): the coefficient
`ω 4^{-m} / (16 (m + 2))` of `|u|²` on the quarter disk is exactly twice `coeffConst m ω`. -/
theorem quarter_disk_slope_coeff (m : ℕ) (ω : ℝ) :
    ω * (4 : ℝ) ^ (-(m : ℤ)) / (16 * (m + 2)) = 2 * coeffConst m ω := by
  unfold coeffConst
  rw [show (32 : ℝ) * (m + 2) = 2 * (16 * (m + 2)) by ring]
  generalize (16 : ℝ) * (m + 2) = D
  ring

/-- **The quarter-disk integral dominates `2 c_m (b² + |u|²)`** (`plane-overlap.html#proof`).
For `ω ≥ 0`, every real `b` and every real `U` (on the page `U = |u|²`),
`2 c_m (b² + U) ≤ ω 4^{-m} (b² + U / (16 (m + 2)))`. The `U`-coefficients agree exactly; the
`b²`-coefficient on the left is `ω 4^{-m} / (16 (m + 2)) ≤ ω 4^{-m}`, which uses `ω ≥ 0`. -/
theorem two_coeffConst_le_quarter_disk (m : ℕ) {ω : ℝ} (hω : 0 ≤ ω) (b U : ℝ) :
    2 * coeffConst m ω * (b ^ 2 + U) ≤
      ω * (4 : ℝ) ^ (-(m : ℤ)) * (b ^ 2 + U / (16 * (m + 2))) := by
  unfold coeffConst
  rw [show (32 : ℝ) * (m + 2) = 2 * (16 * (m + 2)) by ring]
  have h16 : (1 : ℝ) ≤ 16 * (m + 2) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have ha : 0 ≤ ω * (4 : ℝ) ^ (-(m : ℤ)) := mul_nonneg hω (zpow_nonneg (by norm_num) _)
  generalize (16 : ℝ) * (m + 2) = D at h16 ⊢
  generalize ω * (4 : ℝ) ^ (-(m : ℤ)) = a at ha ⊢
  have key : a * b ^ 2 / D ≤ a * b ^ 2 := div_le_self (mul_nonneg ha (sq_nonneg b)) h16
  calc 2 * (a / (2 * D)) * (b ^ 2 + U) = a * b ^ 2 / D + a * (U / D) := by ring
    _ ≤ a * b ^ 2 + a * (U / D) := by linarith
    _ = a * (b ^ 2 + U / D) := by ring

/-- **Summing the scalar bounds over components** (`plane-overlap.html#proof`, last paragraph).
For `F(y) = b + U y` with `b ∈ ℝⁿ` and an `n × m` matrix `U`: if each component integral `I i`
satisfies `c (b_i² + Σ_j U_{ij}²) ≤ I i`, then `c (|b|² + |U|_F²) ≤ Σ_i I i`. This is the
finite-sum algebra only. -/
theorem vector_coeff_sum_le {n m : ℕ} (c : ℝ) (b : Fin n → ℝ) (U : Matrix (Fin n) (Fin m) ℝ)
    (I : Fin n → ℝ) (h : ∀ i : Fin n, c * (b i ^ 2 + ∑ j, U i j ^ 2) ≤ I i) :
    c * ((∑ i, b i ^ 2) + ∑ i, ∑ j, U i j ^ 2) ≤ ∑ i, I i := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h i

/-- **The vector coefficient bound as an integral** (`plane-overlap.html#proof`). Let `μ` be a
measure (on the page, `μ` restricted to `B_{1/2}`) and `y : α → ℝᵐ` the horizontal coordinate.
If each component `x ↦ (b_i + Σ_j U_{ij} y_j(x))²` is integrable and its integral is at least
`c (b_i² + Σ_j U_{ij}²)`, then `c (|b|² + |U|_F²) ≤ ∫ |b + U y|² dμ`. Integrability is used to
exchange the integral with the finite sum over components. -/
theorem vector_coeff_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {n m : ℕ}
    (c : ℝ) (b : Fin n → ℝ) (U : Matrix (Fin n) (Fin m) ℝ) (y : α → Fin m → ℝ)
    (hint : ∀ i : Fin n, Integrable (fun x => (b i + ∑ j, U i j * y x j) ^ 2) μ)
    (h : ∀ i : Fin n,
      c * (b i ^ 2 + ∑ j, U i j ^ 2) ≤ ∫ x, (b i + ∑ j, U i j * y x j) ^ 2 ∂μ) :
    c * ((∑ i, b i ^ 2) + ∑ i, ∑ j, U i j ^ 2) ≤
      ∫ x, (∑ i, (b i + ∑ j, U i j * y x j) ^ 2) ∂μ := by
  rw [integral_finsetSum _ fun i _ => hint i]
  exact vector_coeff_sum_le c b U _ h

/-! ## The nearest-point triangle step -/

/-- **Nearest-point triangle inequality** (`plane-overlap.html#slope`). Let `π` be a nearest-point
map onto a set `S` of a (pseudo)metric space: `π z ∈ S` and `dist z (π z) ≤ dist z w` for all
`w ∈ S`. Then for all points `x` and `a`, `dist a (π a) ≤ dist x a + dist x (π x)`: one reaches
`S` from `a` by going first to `x`, then to `π x`. Membership is used at `x`, minimality at `a`.
On the page `a = Π_P x` and `π = Π_{P'}`. -/
theorem dist_foot_le {X : Type*} [PseudoMetricSpace X] (S : Set X) (π : X → X)
    (hmem : ∀ z : X, π z ∈ S) (hmin : ∀ z : X, ∀ w ∈ S, dist z (π z) ≤ dist z w) (x a : X) :
    dist a (π a) ≤ dist x a + dist x (π x) :=
  calc dist a (π a) ≤ dist a (π x) := hmin a (π x) (hmem x)
    _ ≤ dist a x + dist x (π x) := dist_triangle _ _ _
    _ = dist x a + dist x (π x) := by rw [dist_comm a x]

/-- **Distance from one foot to the other plane** (`plane-overlap.html#slope`). For affine
subspaces `s, s'` of a Euclidean affine space, where `s` is nonempty and its direction admits an
orthogonal projection (e.g. `s` is finite-dimensional), and every point `x`,
`dist(Π_s x, s') ≤ dist(x, s) + dist(x, s')`, with distances to sets given by `Metric.infDist`.
This is the estimate `|F(y)| ≤ dist(x, P) + dist(x, P')` of the page. The step
`dist(x, Π_s x) = dist(x, s)` is `EuclideanGeometry.dist_orthogonalProjection_eq_infDist`. -/
theorem infDist_orthogonalProjection_le {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (s s' : AffineSubspace ℝ P)
    [Nonempty s] [s.direction.HasOrthogonalProjection] (x : P) :
    Metric.infDist (EuclideanGeometry.orthogonalProjection s x : P) (s' : Set P) ≤
      Metric.infDist x (s : Set P) + Metric.infDist x (s' : Set P) := by
  have h : Metric.infDist (EuclideanGeometry.orthogonalProjection s x : P) (s' : Set P) ≤
      Metric.infDist x (s' : Set P) + dist (EuclideanGeometry.orthogonalProjection s x : P) x :=
    Metric.infDist_le_infDist_add_dist
  rw [dist_comm, EuclideanGeometry.dist_orthogonalProjection_eq_infDist] at h
  linarith

/-! ## Operator norm and Frobenius norm -/

/-- **Operator norm is at most Frobenius norm** (`plane-overlap.html#slope`). For a real `n × m`
matrix `A` and `v ∈ ℝᵐ`, `|A v|² ≤ |A|_F² |v|²`, i.e.
`Σ_i (Σ_j A_{ij} v_j)² ≤ (Σ_i Σ_j A_{ij}²) Σ_j v_j²`. Each row is Cauchy–Schwarz
(`Finset.sum_mul_sq_le_sq_mul_sq`). Taking `|v| = 1` gives the operator-norm bound. -/
theorem sum_sq_mulVec_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (v : Fin m → ℝ) :
    (∑ i, (∑ j, A i j * v j) ^ 2) ≤ (∑ i, ∑ j, A i j ^ 2) * ∑ j, v j ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end RicciFlow.MeasureTheory.PlaneOverlapMoments
