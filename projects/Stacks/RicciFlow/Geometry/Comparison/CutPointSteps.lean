/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Elementary steps behind the first cut point

Source: Differential Geometry Stacks, foundations, "Where minimizing geodesics first meet"
(`foundations/cut-points/`): sections `#first-cut`, `#opposite-velocities`,
`#rescaling-normal-balls` (with its boxed formula `#injectivity-radius-rescaling`) and
`#polar-integration` (with its paragraphs `#cut-graph-volume` and `#image-of-null-set`).

The page proves Klingenberg's lemma with fixed basepoint: at a nearest cut point `q` of `p`,
either a minimizing geodesic is conjugate at `q`, or there are exactly two minimizing
geodesics and their unit terminal velocities are opposite. This file checks the finite
dimensional linear algebra and measure theory steps of that argument. The Riemannian
statements themselves (cut times, the exponential map, the cut locus) are not formalized
here; each declaration says which step it supplies.

Throughout, `E` is a real inner product space; on the page it is a tangent space with the
metric inner product.

* Corner shortening (`#first-cut`, the fold-out on the nearest cut point). For unit vectors `a ≠ b`
  we have `‖a + b‖ < 2` (`norm_add_lt_two_of_ne`). In normal coordinates at a corner the points a
  distance `ε` before and after the corner are `-ε a` and `ε b`; the straight segment between them
  has length `ε ‖a + b‖ + o ε`. If `|o ε| ≤ κ ε²` for `0 < ε < ε₁`, then this length is `< 2 ε` for
  all sufficiently small `ε > 0` (`corner_shortening`). The `O(ε²)` form of the error is the
  hypothesis we state; the page writes `o(ε)`.
* Opposite velocities (`#opposite-velocities`). For unit `a, b` with `a + b ≠ 0`, the
  direction `w = -(a + b)` has `⟪a, w⟫ = ⟪b, w⟫ = -(1 + ⟪a, b⟫) < 0`
  (`opposite_velocities`). So both length derivatives `⟪a, w⟫`, `⟪b, w⟫` of the two branches
  can be made negative exactly when `a + b ≠ 0` (`exists_common_descent_iff`); this is why the
  page concludes `b = -a`.
* Rescaling (`#rescaling-normal-balls`, `#injectivity-radius-rescaling`). With
  `|v|_{cg} = √c |v|_g`, the `cg`-ball of radius `√c s` equals the `g`-ball of radius `s`
  (`scaled_ball_eq`), and the supremum of admissible radii scales by `√c`
  (`sSup_scaled_radii`). For `c = 1 / r²` a lower bound `ι` in the metric `g / r²` gives
  the lower bound `r ι` for `g` (`lower_bound_rescaled`).
* Radial graph (`#cut-graph-volume`). The graph `{(u, t) | t = f u}` of a measurable
  function has measure zero for `μ.prod ν` whenever `ν` on `ℝ` is s-finite and gives every
  point measure zero (`prod_graph_eq_zero`); this covers the polar density `t ^ (n - 1) dt`.
  The page's `δ`-slicing bound is `sum_slices_le`.
* Null images (`#image-of-null-set`). A map of `ℝⁿ` differentiable on a Lebesgue null set
  sends it to a null set (`volume_image_eq_zero`, Mathlib's
  `addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero`). The page's chart and
  cube argument, and the passage from tangent space to manifold, are not formalized here.
-/

namespace RicciFlow.Geometry.Comparison.CutPointSteps

open MeasureTheory Pointwise

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Corner shortening, linear part.** Two distinct unit vectors `a ≠ b` in a real inner
product space satisfy `‖a + b‖ < 2`. Proof: `‖a + b‖² = 4 - ‖a - b‖²` by the parallelogram
law for unit vectors, and `‖a - b‖ > 0` because `a ≠ b`. Equality `a = b` gives `‖a + b‖ = 2`,
so the hypothesis `a ≠ b` is needed. -/
theorem norm_add_lt_two_of_ne {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    ‖a + b‖ < 2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_sub_sq_real a b
  have h3 : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have h4 : 0 ≤ ‖a + b‖ := norm_nonneg _
  rw [ha, hb] at h1 h2
  nlinarith

omit [InnerProductSpace ℝ E] in
/-- **Corner shortening at one scale.** For any vectors `a, b` (in use, distinct unit
vectors, so that `2 - ‖a + b‖ > 0`), let `ε > 0` and suppose the error term satisfies
`|o ε| ≤ κ ε²` with `κ ε < 2 - ‖a + b‖`. Then the shortened length `ε ‖a + b‖ + o ε` is
strictly less than the corner length `2 ε`. The bound on `o` controls the error, and
`κ ε < 2 - ‖a + b‖` makes it smaller than the gain `(2 - ‖a + b‖) ε`. -/
theorem corner_shortening_of_lt {a b : E} {κ ε : ℝ} {o : ℝ → ℝ} (hε : 0 < ε)
    (ho : |o ε| ≤ κ * ε ^ 2) (hκ : κ * ε < 2 - ‖a + b‖) :
    ε * ‖a + b‖ + o ε < 2 * ε := by
  have h1 : o ε ≤ κ * ε ^ 2 := (le_abs_self _).trans ho
  have h2 : κ * ε * ε < (2 - ‖a + b‖) * ε := mul_lt_mul_of_pos_right hκ hε
  nlinarith

/-- **Corner shortening** (fold-out in `#first-cut`). Let `a ≠ b` be unit vectors (the two terminal
velocities at a corner, in normal coordinates) and let `o` be an error term with
`|o ε| ≤ κ ε²` for `0 < ε < ε₁`. Then there is `ε₀ > 0` such that for `0 < ε < ε₀` the
length `ε ‖a + b‖ + o ε` of the straight segment from `-ε a` to `ε b` is less than `2 ε`.
One can take `ε₀ = min ε₁ ((2 - ‖a + b‖) / (κ + 1))`; the hypothesis forces `κ ≥ 0`. -/
theorem corner_shortening {a b : E} {κ ε₁ : ℝ} {o : ℝ → ℝ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a ≠ b) (hε₁ : 0 < ε₁) (ho : ∀ ε : ℝ, 0 < ε → ε < ε₁ → |o ε| ≤ κ * ε ^ 2) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ε * ‖a + b‖ + o ε < 2 * ε := by
  have hd : 0 < 2 - ‖a + b‖ := sub_pos.mpr (norm_add_lt_two_of_ne ha hb hab)
  have hκ : 0 ≤ κ := by
    have h := (abs_nonneg _).trans (ho (ε₁ / 2) (by linarith) (by linarith))
    have hsq : 0 < (ε₁ / 2) ^ 2 := by positivity
    by_contra hneg
    nlinarith
  refine ⟨min ε₁ ((2 - ‖a + b‖) / (κ + 1)), lt_min hε₁ (by positivity), ?_⟩
  intro ε hε hεlt
  have hlt1 : ε < ε₁ := hεlt.trans_le (min_le_left _ _)
  have hlt2 : ε < (2 - ‖a + b‖) / (κ + 1) := hεlt.trans_le (min_le_right _ _)
  have hlt3 : (κ + 1) * ε < 2 - ‖a + b‖ := by
    rwa [lt_div_iff₀ (by linarith), mul_comm] at hlt2
  exact corner_shortening_of_lt hε (ho ε hε hlt1) (by nlinarith)

/-- **Opposite velocities** (`#opposite-velocities`). Let `a, b` be unit vectors with
`a + b ≠ 0` and move in the direction `w = -(a + b)`. Then both first variations of length,
`⟪a, w⟫` and `⟪b, w⟫`, equal `-(1 + ⟪a, b⟫)`, and this number is negative. The unit norms give
`⟪a, a⟫ = ⟪b, b⟫ = 1`; negativity uses `‖a + b‖² = 2 (1 + ⟪a, b⟫) > 0`, which is where
`a + b ≠ 0` enters. -/
theorem opposite_velocities {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a + b ≠ 0) :
    inner ℝ a (-(a + b)) = -(1 + inner ℝ a b) ∧ inner ℝ b (-(a + b)) = -(1 + inner ℝ a b) ∧
      -(1 + inner ℝ a b) < 0 := by
  have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha, one_pow]
  have hbb : inner ℝ b b = 1 := by rw [real_inner_self_eq_norm_sq, hb, one_pow]
  have hsq := norm_add_sq_real a b
  have hpos : 0 < ‖a + b‖ := norm_pos_iff.mpr hab
  rw [ha, hb] at hsq
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_neg_right, inner_add_right, haa]
  · rw [inner_neg_right, inner_add_right, hbb, real_inner_comm, add_comm]
  · nlinarith

/-- **When both branches can be shortened.** For unit vectors `a, b` there is a direction `w`
with `⟪a, w⟫ < 0` and `⟪b, w⟫ < 0` (both length derivatives negative) if and only if
`a + b ≠ 0`. If `a + b = 0` then `⟪b, w⟫ = -⟪a, w⟫`, so the two derivatives never share a
sign; otherwise `w = -(a + b)` works by `opposite_velocities`. -/
theorem exists_common_descent_iff {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (∃ w : E, inner ℝ a w < 0 ∧ inner ℝ b w < 0) ↔ a + b ≠ 0 := by
  constructor
  · rintro ⟨w, h1, h2⟩ hab
    have h : inner ℝ (a + b) w = 0 := by rw [hab, inner_zero_left]
    rw [inner_add_left] at h
    linarith
  · intro hab
    obtain ⟨h1, h2, h3⟩ := opposite_velocities ha hb hab
    exact ⟨-(a + b), by rw [h1]; exact h3, by rw [h2]; exact h3⟩

end InnerProduct

section Rescaling

/-- **Rescaled tangent balls** (`#rescaling-normal-balls`). Let `N v` be the length of `v`
for a metric `g` and `c > 0`, so that `√c * N v` is its length for `c g`. The `c g`-ball of
radius `√c * s` is the `g`-ball of radius `s`. Only `√c > 0` is used; `N` is arbitrary. -/
theorem scaled_ball_eq {V : Type*} (N : V → ℝ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    {v : V | Real.sqrt c * N v < Real.sqrt c * s} = {v : V | N v < s} := by
  ext v
  exact mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr hc)

/-- **Injectivity radius under constant rescaling** (`#injectivity-radius-rescaling`).
Let `N` be the `g`-length on a tangent space and `Good B` any property of a tangent set `B`
(on the page: the exponential map is a diffeomorphism on `B`). The admissible radii for `c g`
are the positive `R` with `Good {v | √c * N v < R}`. Their supremum is `√c` times the supremum
of the admissible radii for `g`, so `inj_{cg}(p) = √c * inj_g(p)`. The two sets of radii
correspond by `R ↦ √c * R`. Here `sSup` is the real supremum; if the radii are unbounded both
sides take Lean's junk value `0`, so infinite injectivity radius is not described by this
statement. -/
theorem sSup_scaled_radii {V : Type*} (N : V → ℝ) (Good : Set V → Prop) {c : ℝ}
    (hc : 0 < c) :
    sSup {R : ℝ | 0 < R ∧ Good {v : V | Real.sqrt c * N v < R}} =
      Real.sqrt c * sSup {R : ℝ | 0 < R ∧ Good {v : V | N v < R}} := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hset : {R : ℝ | 0 < R ∧ Good {v : V | Real.sqrt c * N v < R}} =
      Real.sqrt c • {R : ℝ | 0 < R ∧ Good {v : V | N v < R}} := by
    ext R
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨hR, hG⟩
      have hR' : Real.sqrt c * (R / Real.sqrt c) = R := mul_div_cancel₀ R hs.ne'
      refine ⟨R / Real.sqrt c, ⟨div_pos hR hs, ?_⟩, by rw [smul_eq_mul, hR']⟩
      rw [← scaled_ball_eq N hc, hR']
      exact hG
    · rintro ⟨y, ⟨hy, hG⟩, rfl⟩
      refine ⟨by rw [smul_eq_mul]; positivity, ?_⟩
      rw [smul_eq_mul, scaled_ball_eq N hc]
      exact hG
  rw [hset, Real.sSup_smul_of_nonneg hs.le, smul_eq_mul]

/-- **The metric `g / r²`** (`#injectivity-radius-rescaling`, example). For `r > 0` we have
`√(1 / r²) = 1 / r`. Hence if `ι` is a lower bound for an injectivity radius measured in
`g / r²`, i.e. `ι ≤ √(1 / r²) * I` where `I` is the injectivity radius for `g`, then
`r * ι ≤ I`: the bound becomes `r ι` in the original metric. -/
theorem lower_bound_rescaled {r ι I : ℝ} (hr : 0 < r) (h : ι ≤ Real.sqrt (1 / r ^ 2) * I) :
    r * ι ≤ I := by
  rw [one_div, Real.sqrt_inv, Real.sqrt_sq hr.le] at h
  calc r * ι ≤ r * (r⁻¹ * I) := mul_le_mul_of_nonneg_left h hr.le
    _ = I := by field_simp

end Rescaling

section Measure

/-- **The radial graph is null** (`#cut-graph-volume`). Let `μ` be any measure on a
measurable space `X` (on the page, area on the unit tangent sphere) and `ν` an s-finite
measure on `ℝ` with `ν {t} = 0` for every point (Lebesgue measure, or the polar density
`t ^ (n - 1) dt`). For a measurable `f : X → ℝ` (the finite cut time), the graph
`{(u, t) | t = f u}` has `μ.prod ν`-measure zero: by `Measure.prod_apply` its measure is
`∫⁻ u, ν {f u} ∂μ = 0`. Measurability of `f` makes the graph measurable. -/
theorem prod_graph_eq_zero {X : Type*} [MeasurableSpace X] (μ : Measure X) (ν : Measure ℝ)
    [SFinite ν] [NullSingletonClass ν] {f : X → ℝ} (hf : Measurable f) :
    (μ.prod ν) {p : X × ℝ | p.2 = f p.1} = 0 := by
  have hs : MeasurableSet {p : X × ℝ | p.2 = f p.1} :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  have hsec : ∀ x : X, Prod.mk x ⁻¹' {p : X × ℝ | p.2 = f p.1} = {f x} := fun x => by
    ext y
    simp
  rw [Measure.prod_apply hs]
  simp [hsec]

/-- **The `δ`-slicing bound** (`#cut-graph-volume`). Let `D i` (finitely many `i`) be
pairwise disjoint measurable subsets of `S` (direction sets whose cut time lies in the
`i`-th interval of length at most `δ`, inside the unit sphere `S`). Then
`∑ i, μ (D i) * (R ^ (n - 1) * δ) ≤ μ S * R ^ (n - 1) * δ`. Here `R ^ (n - 1) * δ` bounds
the polar volume of a slab of thickness `δ` inside radius `R`; the statement is about the
sum only, and any value `R ^ (n - 1) * δ` in `[0, ∞]` is allowed. -/
theorem sum_slices_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*} [Fintype ι]
    (D : ι → Set X) (S : Set X) (hD : ∀ i, MeasurableSet (D i))
    (hdisj : Pairwise (Function.onFun Disjoint D)) (hS : ∀ i, D i ⊆ S) (R δ : ENNReal)
    (n : ℕ) : (∑ i, μ (D i) * (R ^ (n - 1) * δ)) ≤ μ S * R ^ (n - 1) * δ := by
  rw [← Finset.sum_mul, mul_assoc]
  gcongr
  calc (∑ i, μ (D i)) = μ (⋃ i, D i) := by
        rw [measure_iUnion hdisj hD, tsum_fintype]
    _ ≤ μ S := measure_mono (Set.iUnion_subset hS)

/-- **Null sets have null images** (`#image-of-null-set`). If `f : ℝⁿ → ℝⁿ` (Euclidean
space) is differentiable on a set `s` of Lebesgue measure zero, then `f '' s` has Lebesgue
measure zero. This is Mathlib's
`addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` for `volume`; the page proves
it by a Lipschitz cube covering in charts, which is not formalized here. -/
theorem volume_image_eq_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hf : DifferentiableOn ℝ f s) (hs : volume s = 0) :
    volume (f '' s) = 0 :=
  addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hf hs

end Measure

end RicciFlow.Geometry.Comparison.CutPointSteps
