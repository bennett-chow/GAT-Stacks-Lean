/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Density one: chords, rays, corners, graphs and the triple junction

This file checks the explicit calculations on the page "Density one and regularity"
(`/geometric-measure-theory/simple-points.html`, Geometric Measure Theory, Chapter 12, §19).
For a one-dimensional varifold the *mass ratio* `A(x, r)` is the length, counted with
multiplicity, inside the open ball `B_r(x)`, divided by `2r`; its limit as `r ↓ 0` is the density.

* Chord (item `#reading`). For two perpendicular lines of weight one, the horizontal axis and the
  vertical axis, and the centre `(d, 0)`, a point `(0, t)` of the vertical line lies in
  `B_r((d, 0))` exactly when `d² + t² < r²`. These `t` form the interval
  `(-√(r² - d²), √(r² - d²))`, of Lebesgue measure `2√(r² - d²)` (`volume_chord`; when
  `r² ≤ d²` the square root is `0` and the set is empty). The horizontal line contributes
  `2r`, so for `r > 0` we get `A((d, 0), r) = 1 + √(max{0, 1 - (d/r)²})`
  (`crossingMassRatio_eq`), and for `d ≥ 0`, `r > 0` the ratio equals one exactly when `r ≤ d`
  (`crossingMassRatio_eq_one_iff`).
* Rays (items `#crossing`, `#reading`, `#junction`). The ray `{s e : s ≥ 0}` with a unit direction
  `e` meets `B_r(0)` in parameters of length `r`, whatever the direction (`volume_ray`), so `k`
  rays from the centre have mass ratio `k / 2` (`raysMassRatio_eq`): one for two rays, at any
  angle.
* Corner force (item `#corner`). For orthogonal unit vectors `‖e₁ + e₂‖² = 2`
  (`corner_force_sq`). The page uses this through the first-variation formula
  `δV(X) = -X(0) · (e₁ + e₂)` for two rays; that formula is not proved here.
* Graph sandwich (item `#easy`). In the Euclidean (`L²`) product, if `‖u y‖ ≤ η ‖y‖` then
  `‖y‖ ≤ ‖(y, u y)‖ ≤ √(1 + η²) ‖y‖` (`graph_norm_sandwich`). If for each `η > 0` a function
  `A` satisfies `(1 + η²)^(-m/2) ≤ A r ≤ (1 + η²)^(m/2)` for all sufficiently small `r > 0`, then
  `A r → 1` as `r ↓ 0` (`tendsto_one_of_ratio_bounds`). The area comparison that produces these
  bounds for a `C¹` graph (projection and Lipschitz images of disks) is not proved here.
* Triple junction (item `#junction`). The directions `(1, 0)`, `(-1/2, √3/2)`, `(-1/2, -√3/2)` are
  unit vectors that sum to zero, with pairwise inner products `-1/2` (angles of `120°`), and the
  three rays have mass ratio `3r / (2r) = 3/2` at the vertex (`junction_balanced`). The vanishing
  of the first variation is the page's consequence of the zero sum; it is not proved here.

The analytic side of the page (density at least one at support points of an integral varifold
under Allard's hypotheses, and the gap `γ`) is not proved here. The lower density bound is in Ziyang
Qin's `DifferentialGeometry` library (`DifferentialGeometry/Analysis/GeometricMeasure/Monotonicity/
DensityBounds.lean`, theorem `exists_density_bounds_of_allardHypotheses`); this file does not
import it.
-/

namespace RicciFlow.MeasureTheory.DensityOneChords

open _root_.MeasureTheory

/-- The mass ratio `A((d, 0), r)` of the two perpendicular coordinate lines of weight one in
`ℝ²` about the centre `(d, 0)`. The first term is the length of the horizontal line
`{(s, 0)}` inside the open ball `B_r((d, 0))` (parameters with `(s - d)² < r²`); the second is
the length of the vertical line `{(0, t)}` inside the same ball (parameters with
`d² + t² < r²`). Lengths are Lebesgue measures of the parameter sets, and the sum is divided by
`2r`, the length of a diameter. The value is meaningful for `r > 0`. -/
noncomputable def crossingMassRatio (d r : ℝ) : ℝ :=
  ((volume {s : ℝ | (s - d) ^ 2 < r ^ 2}).toReal +
    (volume {t : ℝ | d ^ 2 + t ^ 2 < r ^ 2}).toReal) / (2 * r)

/-- The three outgoing unit directions of the symmetric triple junction in the Euclidean plane:
`(1, 0)`, `(-1/2, √3/2)` and `(-1/2, -√3/2)`, at angles `0°`, `120°` and `240°`. -/
noncomputable def junctionDirection : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[-1 / 2, Real.sqrt 3 / 2], !₂[-1 / 2, -(Real.sqrt 3 / 2)]]

/-- The chord as an interval: the parameters `t` with `d² + t² < r²` (the points `(0, t)` of the
vertical line in the open ball of radius `r` about `(d, 0)`) form the open interval
`(-√(r² - d²), √(r² - d²))`. No hypothesis is needed: when `r² ≤ d²` the real square root is `0`
and both sides are empty. -/
theorem chord_eq_Ioo (d r : ℝ) :
    {t : ℝ | d ^ 2 + t ^ 2 < r ^ 2} =
      Set.Ioo (-Real.sqrt (r ^ 2 - d ^ 2)) (Real.sqrt (r ^ 2 - d ^ 2)) := by
  ext t
  change d ^ 2 + t ^ 2 < r ^ 2 ↔ t ∈ Set.Ioo _ _
  rw [Set.mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg t), sq_abs]
  constructor <;> intro h <;> linarith

/-- Chord length (page item `#reading`): the vertical line meets the open ball of radius `r`
about `(d, 0)` in a chord of length `2√(r² - d²)`. Here the length is the Lebesgue measure of the
parameter set `{t | d² + t² < r²}`. For `r ≤ |d|` the square root is `0`, so the chord is empty;
this is the page's "no contribution when `r ≤ d`" for `d ≥ 0`, `r ≥ 0`. -/
theorem volume_chord (d r : ℝ) :
    volume {t : ℝ | d ^ 2 + t ^ 2 < r ^ 2} = ENNReal.ofReal (2 * Real.sqrt (r ^ 2 - d ^ 2)) := by
  rw [chord_eq_Ioo, Real.volume_Ioo]
  congr 1
  ring

/-- Ray length (page items `#crossing`, `#reading`): for a unit vector `e` of a real normed space,
the ray `{s • e : s ≥ 0}` meets the open ball of radius `r` about the origin in parameters of
Lebesgue measure `r`, independent of the direction. The unit length of `e` is used to write
`‖s • e‖ = s`. For `r ≤ 0` both sides are `0`. -/
theorem volume_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E)
    (he : ‖e‖ = 1) (r : ℝ) :
    volume {s : ℝ | 0 ≤ s ∧ ‖s • e‖ < r} = ENNReal.ofReal r := by
  have hset : {s : ℝ | 0 ≤ s ∧ ‖s • e‖ < r} = Set.Ico 0 r := by
    ext s
    change (0 ≤ s ∧ ‖s • e‖ < r) ↔ s ∈ Set.Ico 0 r
    rw [Set.mem_Ico, norm_smul, he, mul_one, Real.norm_eq_abs]
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨h0, by rwa [abs_of_nonneg h0] at h⟩
    · rintro ⟨h0, h⟩
      exact ⟨h0, by rwa [abs_of_nonneg h0]⟩
  rw [hset, Real.volume_Ico, sub_zero]

/-- Mass ratio of `k` rays at their common endpoint (page items `#reading`, `#junction`): if
`e : Fin k → E` are unit directions and `r > 0`, the total length of the `k` rays inside the open
ball of radius `r` about the vertex, divided by `2r`, is `k / 2`. Each ray contributes `r` by
`volume_ray`; `r > 0` is used to cancel `r`. For `k = 2` this is the page's ratio one at a vertex,
at every radius and every angle; for `k = 3` it is the junction density `3/2`. -/
theorem raysMassRatio_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (e : Fin k → E) (he : ∀ i, ‖e i‖ = 1) {r : ℝ} (hr : 0 < r) :
    (∑ i, (volume {s : ℝ | 0 ≤ s ∧ ‖s • e i‖ < r}).toReal) / (2 * r) = k / 2 := by
  have h : ∀ i, (volume {s : ℝ | 0 ≤ s ∧ ‖s • e i‖ < r}).toReal = r := fun i => by
    rw [volume_ray (e i) (he i) r, ENNReal.toReal_ofReal hr.le]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_mul_right _ _ hr.ne'

/-- The square root of `max 0 x` equals the square root of `x`, since `Real.sqrt` is `0` on
nonpositive reals. -/
theorem sqrt_max_zero (x : ℝ) : Real.sqrt (max 0 x) = Real.sqrt x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h, Real.sqrt_zero, Real.sqrt_eq_zero'.mpr h]

/-- The crossing formula (page item `#reading`): for two perpendicular lines of weight one and the
centre `(d, 0)`, at every radius `r > 0`,
`A((d, 0), r) = 1 + √(max{0, 1 - (d/r)²})`.
The horizontal line gives `2r` and the vertical chord gives `2√(r² - d²) = 2r√(1 - (d/r)²)`
(`volume_chord`); `r > 0` is used for the horizontal interval `(d - r, d + r)`, for
`√(r²) = r` and for the division. No sign condition on `d` is needed. -/
theorem crossingMassRatio_eq (d : ℝ) {r : ℝ} (hr : 0 < r) :
    crossingMassRatio d r = 1 + Real.sqrt (max 0 (1 - (d / r) ^ 2)) := by
  have hr0 : r ≠ 0 := hr.ne'
  have h1 : {s : ℝ | (s - d) ^ 2 < r ^ 2} = Set.Ioo (d - r) (d + r) := by
    ext s
    change (s - d) ^ 2 < r ^ 2 ↔ s ∈ Set.Ioo (d - r) (d + r)
    rw [Set.mem_Ioo, sq_lt_sq, abs_of_pos hr, abs_sub_lt_iff]
    constructor
    · rintro ⟨h, h'⟩
      constructor <;> linarith
    · rintro ⟨h, h'⟩
      constructor <;> linarith
  have key : Real.sqrt (r ^ 2 - d ^ 2) = r * Real.sqrt (1 - (d / r) ^ 2) := by
    rw [show r ^ 2 - d ^ 2 = r ^ 2 * (1 - (d / r) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  unfold crossingMassRatio
  rw [h1, volume_chord, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by positivity), sqrt_max_zero, key, div_eq_iff (by positivity)]
  ring

/-- When the crossing ratio is one (page item `#reading`): for `d ≥ 0` and `r > 0`,
`A((d, 0), r) = 1` exactly when `r ≤ d`. So the largest radius at which the ratio stays one is
`d`, which tends to `0` as the centre approaches the crossing; at `d = 0` the ratio is `2` at every
radius. The hypothesis `d ≥ 0` is used to compare `d / r` with `1` (for `d < 0` the condition
would be `r ≤ |d|`). -/
theorem crossingMassRatio_eq_one_iff {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r) :
    crossingMassRatio d r = 1 ↔ r ≤ d := by
  rw [crossingMassRatio_eq d hr]
  constructor
  · intro h
    by_contra hlt
    have hq : (d / r) ^ 2 < 1 :=
      pow_lt_one₀ (div_nonneg hd hr.le) ((div_lt_one hr).mpr (lt_of_not_ge hlt)) two_ne_zero
    have hpos : 0 < Real.sqrt (max 0 (1 - (d / r) ^ 2)) :=
      Real.sqrt_pos.mpr (lt_max_of_lt_right (by linarith))
    linarith
  · intro h
    have hq : 1 ≤ (d / r) ^ 2 := one_le_pow₀ ((one_le_div hr).mpr h)
    rw [max_eq_left (by linarith), Real.sqrt_zero, add_zero]

/-- Corner force (page item `#corner`): for unit vectors `e₁`, `e₂` of a real inner product space
with `⟪e₁, e₂⟫ = 0` (two rays at a right angle), `‖e₁ + e₂‖² = 1 + 1 = 2`. The page reads this as
a nonzero point force `-X(0) · (e₁ + e₂)` at the vertex; the first-variation formula itself is not
proved here. -/
theorem corner_force_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e₁ e₂ : F) (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1) (h : inner ℝ e₁ e₂ = 0) :
    ‖e₁ + e₂‖ ^ 2 = 2 := by
  rw [norm_add_sq_real, h₁, h₂, h]
  norm_num

/-- Graph sandwich (page item `#easy`): in the Euclidean product `WithLp 2 (E × F)`, whose norm is
`‖(y, z)‖ = √(‖y‖² + ‖z‖²)`, a graph point `(y, u y)` with `‖u y‖ ≤ η ‖y‖` satisfies
`‖y‖ ≤ ‖(y, u y)‖ ≤ √(1 + η²) ‖y‖`. The lower bound needs no hypothesis; the hypothesis on `u y`
gives `‖u y‖² ≤ η² ‖y‖²` for the upper bound. On the page this is applied with `u(0) = 0` and
`‖Du‖ ≤ η`, which give `‖u y‖ ≤ η ‖y‖`. -/
theorem graph_norm_sandwich {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (u : E → F) (η : ℝ) (y : E) (hu : ‖u y‖ ≤ η * ‖y‖) :
    ‖y‖ ≤ ‖WithLp.toLp 2 (y, u y)‖ ∧
      ‖WithLp.toLp 2 (y, u y)‖ ≤ Real.sqrt (1 + η ^ 2) * ‖y‖ := by
  have hn : ‖WithLp.toLp 2 (y, u y)‖ = Real.sqrt (‖y‖ ^ 2 + ‖u y‖ ^ 2) :=
    WithLp.prod_norm_eq_of_L2 _
  rw [hn]
  constructor
  · calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
      _ ≤ Real.sqrt (‖y‖ ^ 2 + ‖u y‖ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖u y‖])
  · have h2 : ‖u y‖ ^ 2 ≤ η ^ 2 * ‖y‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hu 2
      rwa [mul_pow] at this
    calc Real.sqrt (‖y‖ ^ 2 + ‖u y‖ ^ 2) ≤ Real.sqrt ((1 + η ^ 2) * ‖y‖ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt (1 + η ^ 2) * ‖y‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg y)]

/-- The power `(1 + η²)^a` tends to `1` as `η → 0`, for every real exponent `a`. -/
theorem tendsto_one_add_sq_rpow (a : ℝ) :
    Filter.Tendsto (fun η : ℝ => (1 + η ^ 2) ^ a) (nhds 0) (nhds 1) := by
  have hc : ContinuousAt (fun η : ℝ => (1 + η ^ 2) ^ a) 0 :=
    ContinuousAt.rpow_const (by fun_prop) (Or.inl (by simp))
  simpa using hc.tendsto

/-- The squeeze to density one (page item `#easy`): let `A` be a real function of the radius
`r` (the mass ratio) and `m` a natural number. Suppose that for every `η > 0` the bounds
`(1 + η²)^(-m/2) ≤ A r ≤ (1 + η²)^(m/2)` hold for all sufficiently small `r > 0`. Then `A r → 1`
as `r ↓ 0`. Both bounds tend to `1` as `η → 0` (`tendsto_one_add_sq_rpow`); given `ε > 0` one fixed
`η` puts both within `ε` of `1`, and the hypothesis for that `η` traps `A r`. -/
theorem tendsto_one_of_ratio_bounds (m : ℕ) (A : ℝ → ℝ)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ r in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 + η ^ 2) ^ (-(m : ℝ) / 2) ≤ A r ∧ A r ≤ (1 + η ^ 2) ^ ((m : ℝ) / 2)) :
    Filter.Tendsto A (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hboth : ∀ᶠ η in nhds (0 : ℝ),
      dist ((1 + η ^ 2) ^ (-(m : ℝ) / 2)) 1 < ε ∧ dist ((1 + η ^ 2) ^ ((m : ℝ) / 2)) 1 < ε :=
    (Metric.tendsto_nhds.mp (tendsto_one_add_sq_rpow _) ε hε).and
      (Metric.tendsto_nhds.mp (tendsto_one_add_sq_rpow _) ε hε)
  have hpos : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (dist ((1 + η ^ 2) ^ (-(m : ℝ) / 2)) 1 < ε ∧ dist ((1 + η ^ 2) ^ ((m : ℝ) / 2)) 1 < ε) ∧
        η ∈ Set.Ioi 0 :=
    (hboth.filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin
  obtain ⟨η, ⟨hlo, hhi⟩, hη⟩ := hpos.exists
  filter_upwards [h η hη] with r hr
  rw [Real.dist_eq, abs_lt] at hlo hhi ⊢
  constructor <;> linarith [hr.1, hr.2, hlo.1, hhi.2]

/-- Squared norm of a vector `(a, b)` of the Euclidean plane: `a² + b²`. -/
theorem norm_sq_vec2 (a b : ℝ) : ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Inner product of two vectors of the Euclidean plane: `⟪(a, b), (c, d)⟫ = a c + b d`. -/
theorem inner_vec2 (a b c d : ℝ) :
    inner ℝ (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] = a * c + b * d := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The symmetric triple junction (page item `#junction`). The three directions
`junctionDirection` sum to zero, each has length one, any two have inner product `-1/2`
(angles of `120°`), and for every `r > 0` the three rays from the vertex have total length `3r`
in the open ball of radius `r`, so the mass ratio at the vertex is `3r / (2r) = 3/2`
(`raysMassRatio_eq` with `k = 3`). The vanishing of the first variation, which the page derives
from the zero sum, is not proved here. -/
theorem junction_balanced :
    (∑ i, junctionDirection i = 0) ∧ (∀ i, ‖junctionDirection i‖ = 1) ∧
      (∀ i j, i ≠ j → inner ℝ (junctionDirection i) (junctionDirection j) = -1 / 2) ∧
      ∀ r : ℝ, 0 < r →
        (∑ i, (volume {s : ℝ | 0 ≤ s ∧ ‖s • junctionDirection i‖ < r}).toReal) / (2 * r) =
          3 / 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hunit : ∀ i, ‖junctionDirection i‖ = 1 := by
    intro i
    have hsq : ‖junctionDirection i‖ ^ 2 = 1 := by
      fin_cases i <;> simp only [junctionDirection, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, norm_sq_vec2] <;>
        nlinarith [h3]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  refine ⟨?_, hunit, ?_, ?_⟩
  · rw [Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [junctionDirection]
    ring
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [junctionDirection, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, inner_vec2] at hij ⊢ <;>
      first | exact absurd rfl hij | nlinarith [h3]
  · intro r hr
    rw [raysMassRatio_eq junctionDirection hunit hr]
    norm_num

end RicciFlow.MeasureTheory.DensityOneChords
