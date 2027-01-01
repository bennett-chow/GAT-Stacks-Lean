/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Sampling distortion is at most twice the cost of an embedding

Source: Differential Geometry Stacks, *metric-geometry/metric-measure-spaces/sampling*
(sections `#statement` and `#proof`).

Let `X` and `Y` be pseudometric spaces. For two pairs `p = (x, y)` and `q = (x', y')` in
`X × Y`, the **distortion** of the pair is
`e(p, q) = |d(x, x') - d(y, y')| ≥ 0`,
the error made when the distance between `x` and `x'` is read off from `y` and `y'`.
For a probability measure `π` on `X × Y` (a coupling, in the source), the **sampling
distortion** is the average distortion of two independent samples from `π`,
`L(π) = ∫∫ e(p, q) dπ(p) dπ(q) ∈ [0, ∞]`.
For isometric embeddings `i : X → Z` and `j : Y → Z` into a common pseudometric space `Z`,
the **cost** of `π` in `Z` is `c(π) = ∫ d(i x, j y) dπ(x, y) ∈ [0, ∞]`.
Both are lower Lebesgue integrals with values in `[0, ∞]`, so no moment hypothesis is needed.

We prove:

* `abs_dist_sub_dist_le_dist_add_dist` (pointwise bound):
  `e(p, q) ≤ d(i x, j y) + d(i x', j y')`.
  Both distances are measured in `Z`, and the triangle inequality goes through `j y` and `j y'`.
* `abs_dist_sub_dist_le_three` (three pairs): for a third pair `z = (u, v)`,
  `e(p, q) ≤ d(x, u) + d(y, v) + e(z, q) ≤ 2 d(x, u) + e(p, z) + e(q, z)`. The first step is
  the reverse triangle inequality in `X` and in `Y`; the second uses
  `d(y, v) ≤ d(x, u) + e(p, z)`. This is the edge bound averaged in the source's `#proof`.
* `lintegral_distortion_le_two_mul_cost`: `L(π) ≤ 2 c(π)`, that is `L(π)/2 ≤ c(π)`, for every
  probability measure `π` and every pair of isometric embeddings. Integrate the pointwise bound
  in `p` and `q`; since `π(X × Y) = 1`, each of the two terms integrates to `c(π)`.
  The bound holds for each embedding, hence also for the infimum over embeddings.
* `diagonal_distortion_and_cost_eq_zero`: the diagonal plan `x ↦ (x, x)` on `X × X` has
  `L = 0` and cost `0` with `Z = X` and `i = j = id`, so the bound is attained there.
* A two-point example on `{0, 1} ⊂ ℝ` with `μ = ½ δ₀ + ½ δ₁` (`twoPoint`) and the
  independent plan `π = μ ⊗ μ`: `L(π) = 1/2` (`twoPoint_distortion_prod`); every map `i` with
  `d(i 0, i 1) = 1`, in particular every isometric embedding, has cost at least `1/2`
  (`twoPoint_cost_prod_ge`); and the inclusion into `ℝ` has cost exactly `1/2`
  (`twoPoint_cost_prod_id`). So here `L/2 = 1/4 < 1/2 = c`: the lower bound need not be
  attained.
-/

open MeasureTheory
open scoped ENNReal

namespace RicciFlow.MeasureTheory.SamplingDistortion

/-- **Pointwise bound.** If `i : X → Z` and `j : Y → Z` are isometric embeddings into one
pseudometric space `Z`, then for pairs `(x, y)` and `(x', y')` the distortion
`|d(x, x') - d(y, y')|` is at most `d(i x, j y) + d(i x', j y')`.
Since `i` and `j` preserve distances (`hi`, `hj`), `d(x, x') = d(i x, i x')` and
`d(y, y') = d(j y, j y')`; the triangle inequality in `Z` along `i x, j y, j y', i x'` bounds
the first by the second plus the two cross distances, and symmetrically. -/
theorem abs_dist_sub_dist_le_dist_add_dist {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] {i : X → Z} {j : Y → Z} (hi : Isometry i)
    (hj : Isometry j) (x x' : X) (y y' : Y) :
    |dist x x' - dist y y'| ≤ dist (i x) (j y) + dist (i x') (j y') := by
  rw [← hi.dist_eq x x', ← hj.dist_eq y y', abs_sub_le_iff]
  constructor
  · have h := dist_triangle4 (i x) (j y) (j y') (i x')
    have hc := dist_comm (j y') (i x')
    linarith
  · have h := dist_triangle4 (j y) (i x) (i x') (j y')
    have hc := dist_comm (j y) (i x)
    linarith

/-- **Three-pair bound.** For pairs `p = (x, y)`, `q = (x', y')` and a third pair `z = (u, v)`,
writing `e(p, q) = |d(x, x') - d(y, y')|`,
`e(p, q) ≤ d(x, u) + d(y, v) + e(z, q) ≤ 2 d(x, u) + e(p, z) + e(q, z)`.
The first inequality is the reverse triangle inequality `|d(x, x') - d(u, x')| ≤ d(x, u)` in `X`
and its analogue in `Y`. The second uses `d(y, v) ≤ d(x, u) + |d(x, u) - d(y, v)| =
d(x, u) + e(p, z)` and the symmetry `e(z, q) = e(q, z)`. No embedding is needed. -/
theorem abs_dist_sub_dist_le_three {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x x' u : X) (y y' v : Y) :
    |dist x x' - dist y y'| ≤ dist x u + dist y v + |dist u x' - dist v y'| ∧
      dist x u + dist y v + |dist u x' - dist v y'| ≤
        2 * dist x u + |dist x u - dist y v| + |dist x' u - dist y' v| := by
  have hx := abs_le.1 (abs_dist_sub_le x u x')
  have hy := abs_le.1 (abs_dist_sub_le y v y')
  have hz := le_abs_self (dist u x' - dist v y')
  have hz' := neg_abs_le (dist u x' - dist v y')
  have hp := neg_abs_le (dist x u - dist y v)
  constructor
  · rw [abs_sub_le_iff]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · rw [dist_comm x' u, dist_comm y' v]
    linarith

/-- **Sampling distortion is at most twice the cost.** Let `π` be a probability measure on
`X × Y`, and let `i : X → Z`, `j : Y → Z` be isometric embeddings. Then
`L(π) = ∫⁻∫⁻ |d(x, x') - d(y, y')| dπ(x, y) dπ(x', y') ≤ 2 ∫⁻ d(i x, j y) dπ(x, y)`,
that is, `L(π)/2 ≤ c(π)`. Both sides are lower integrals in `[0, ∞]`; no measurability or
moment hypothesis is needed. Integrate the pointwise bound
`abs_dist_sub_dist_le_dist_add_dist` (which uses `hi`, `hj`); a term depending only on one
pair integrates against the other to itself times `π(X × Y) = 1` (`IsProbabilityMeasure`). -/
theorem lintegral_distortion_le_two_mul_cost {X Y Z : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] [PseudoMetricSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    {i : X → Z} {j : Y → Z} (hi : Isometry i) (hj : Isometry j) (π : Measure (X × Y))
    [IsProbabilityMeasure π] :
    ∫⁻ p, ∫⁻ q, ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ∂π ∂π ≤
      2 * ∫⁻ p, ENNReal.ofReal (dist (i p.1) (j p.2)) ∂π := by
  set c : X × Y → ℝ≥0∞ := fun p => ENNReal.ofReal (dist (i p.1) (j p.2)) with hc
  have hpt : ∀ p q : X × Y, ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ≤ c p + c q := by
    intro p q
    rw [hc, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal (abs_dist_sub_dist_le_dist_add_dist hi hj _ _ _ _)
  calc ∫⁻ p, ∫⁻ q, ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2| ∂π ∂π
      ≤ ∫⁻ p, ∫⁻ q, (c p + c q) ∂π ∂π :=
        lintegral_mono fun p => lintegral_mono fun q => hpt p q
    _ = ∫⁻ p, (c p + ∫⁻ q, c q ∂π) ∂π := by
        congr 1
        funext p
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ = 2 * ∫⁻ p, c p ∂π := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
          two_mul]

/-- **The diagonal plan.** For a measure `μ` on `X`, the plan `π = (x ↦ (x, x))_* μ` on
`X × X` has sampling distortion `0` and cost `∫⁻ d(x, y) dπ = 0` (embedding `Z = X`,
`i = j = id`). Both integrands vanish on the diagonal. This is the instance where
`L(π)/2 ≤ c(π)` holds with equality `0 = 0`. -/
theorem diagonal_distortion_and_cost_eq_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) :
    ∫⁻ p, ∫⁻ q, ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2|
        ∂(μ.map fun x => (x, x)) ∂(μ.map fun x => (x, x)) = 0 ∧
      ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂(μ.map fun x => (x, x)) = 0 := by
  have hm : AEMeasurable (fun x : X => (x, x)) μ :=
    (measurable_id.prodMk measurable_id).aemeasurable
  constructor
  · refine le_antisymm ((lintegral_map_le _ hm).trans ?_) bot_le
    refine (lintegral_mono fun x => lintegral_map_le _ hm).trans ?_
    simp
  · refine le_antisymm ((lintegral_map_le _ hm).trans ?_) bot_le
    simp

/-- The uniform probability measure `½ δ₀ + ½ δ₁` on the two-point set `{0, 1} ⊂ ℝ`, a model of
the two-point space with distance `1`. -/
noncomputable def twoPoint : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)

/-- `twoPoint` has total mass `½ + ½ = 1`. -/
instance isProbabilityMeasure_twoPoint : IsProbabilityMeasure twoPoint :=
  ⟨by simp [twoPoint, ENNReal.inv_two_add_inv_two]⟩

/-- Integration against the product `twoPoint ⊗ twoPoint`: each of the four atoms
`(0, 0), (0, 1), (1, 0), (1, 1)` has mass `½ · ½`. No measurability of `f` is needed, since
singletons of `ℝ × ℝ` are measurable. -/
lemma lintegral_twoPoint_prod (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p, f p ∂(twoPoint.prod twoPoint) =
      2⁻¹ * (2⁻¹ * f (0, 0) + 2⁻¹ * f (0, 1)) + 2⁻¹ * (2⁻¹ * f (1, 0) + 2⁻¹ * f (1, 1)) := by
  simp only [twoPoint, Measure.add_prod, Measure.prod_add, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.dirac_prod_dirac, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  ring

private lemma half_add_half (a : ℝ≥0∞) : 2⁻¹ * a + 2⁻¹ * a = a := by
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

/-- **Two-point example, sampling distortion.** For the independent plan
`π = μ ⊗ μ` with `μ = ½ δ₀ + ½ δ₁`, `L(π) = 1/2`: of the `16` ordered pairs of atoms (each of
weight `1/16`), exactly `8` differ in one coordinate only, and those have distortion `1`. -/
theorem twoPoint_distortion_prod :
    ∫⁻ p, ∫⁻ q, ENNReal.ofReal |dist p.1 q.1 - dist p.2 q.2|
        ∂(twoPoint.prod twoPoint) ∂(twoPoint.prod twoPoint) = 2⁻¹ := by
  simp [lintegral_twoPoint_prod, Real.dist_eq, half_add_half]

/-- **Two-point example, lower bound on the cost.** For any maps `i j : ℝ → Z` with
`d(i 0, i 1) = 1` (for instance an isometric embedding of `{0, 1}`), the cost of
`π = μ ⊗ μ` is at least `1/2`: for each `y`, `d(i 0, j y) + d(i 1, j y) ≥ d(i 0, i 1) = 1` by
the triangle inequality, and each of the four atoms has mass `1/4`. -/
theorem twoPoint_cost_prod_ge {Z : Type*} [PseudoMetricSpace Z] (i j : ℝ → Z)
    (hi : dist (i 0) (i 1) = 1) :
    2⁻¹ ≤ ∫⁻ p, ENNReal.ofReal (dist (i p.1) (j p.2)) ∂(twoPoint.prod twoPoint) := by
  have key : ∀ y : ℝ,
      1 ≤ ENNReal.ofReal (dist (i 0) (j y)) + ENNReal.ofReal (dist (i 1) (j y)) := by
    intro y
    rw [← ENNReal.ofReal_add dist_nonneg dist_nonneg, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := dist_triangle (i 0) (j y) (i 1)
    rw [dist_comm (j y) (i 1)] at h
    linarith
  rw [lintegral_twoPoint_prod]
  calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * (2⁻¹ * 1 + 2⁻¹ * 1) := by rw [half_add_half, mul_one]
    _ ≤ 2⁻¹ * (2⁻¹ * (ENNReal.ofReal (dist (i 0) (j 0)) + ENNReal.ofReal (dist (i 1) (j 0))) +
          2⁻¹ * (ENNReal.ofReal (dist (i 0) (j 1)) + ENNReal.ofReal (dist (i 1) (j 1)))) := by
        gcongr <;> exact key _
    _ = _ := by ring

/-- **Two-point example, attained cost.** With `Z = ℝ` and `i = j = id`, the cost of
`π = μ ⊗ μ` is `(0 + 1 + 1 + 0)/4 = 1/2`, so the bound of `twoPoint_cost_prod_ge` is attained,
while `L(π)/2 = 1/4 < 1/2`. -/
theorem twoPoint_cost_prod_id :
    ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂(twoPoint.prod twoPoint) = 2⁻¹ := by
  simp [lintegral_twoPoint_prod, Real.dist_eq, half_add_half]

end RicciFlow.MeasureTheory.SamplingDistortion
