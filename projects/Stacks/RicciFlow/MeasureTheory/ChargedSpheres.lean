/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.IsLUB

/-! # Only countably many spheres carry mass

Let `X` be a pseudometric space with a measurable structure in which open sets are measurable,
let `μ` be an s-finite measure on `X` (for example a finite measure, or a Radon measure on a
proper metric space such as `ℝⁿ`), and fix a point `p`. For a radius `r`, the sphere is
`S(p, r) = {y : dist y p = r}`.

* `countable_sphere_pos`: the set of radii `r` with `μ (S(p, r)) > 0` is countable.
* `countable_closedBall_ne_ball`: for all but countably many `r`,
  `μ (closedBall p r) = μ (ball p r)`. So a density ratio `μ (B(p, r)) / r ^ m` is the same
  with open or closed balls except at countably many radii.
* `exists_seq_null_sphere`: for `s < b` there are radii `s_j ↓ s` in `(s, b)` whose spheres
  are `μ`-null.

The proof is one observation: the spheres are the level sets of the continuous function
`y ↦ dist y p`. They are pairwise disjoint, and an s-finite measure gives positive mass to at
most countably many disjoint measurable sets. This is Mathlib's
`MeasureTheory.Measure.countable_meas_level_set_pos`.

Source: Differential Geometry Stacks Project, geometric measure theory,
`threetheorems/geometric-measure-theory/radial-test.html` (choice of radius with null
sphere), and metric geometry, `threetheorems/metric-geometry/metric-measure-spaces/laws.html`
(balls whose boundary is null).

Normalization: no finiteness of `μ` on balls is needed. The hypothesis `SFinite μ` is the one
used, and it cannot be dropped: counting measure on `ℝ` gives every sphere `{p - r, p + r}`,
`r ≥ 0`, positive mass.
-/

open MeasureTheory Metric Set Filter

namespace RicciFlow.MeasureTheory.ChargedSpheres

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- **Only countably many spheres carry mass.** Let `μ` be an s-finite measure on a
pseudometric space whose open sets are measurable, and let `p` be a point. The radii `r`
whose sphere `{y : dist y p = r}` has positive `μ`-measure form a countable set.

The spheres are the level sets of the continuous, hence measurable, function
`y ↦ dist y p` (this uses `OpensMeasurableSpace X`). Distinct level sets are disjoint, and
`SFinite μ` allows at most countably many disjoint measurable sets of positive measure. -/
theorem countable_sphere_pos (μ : Measure X) [SFinite μ] (p : X) :
    {r : ℝ | 0 < μ (sphere p r)}.Countable :=
  Measure.countable_meas_level_set_pos (μ := μ)
    (continuous_id.dist continuous_const).measurable

/-- **Open and closed balls have the same mass for all but countably many radii.** Let `μ`
be an s-finite measure on a pseudometric space whose open sets are measurable, and `p` a
point. Then `μ (closedBall p r) = μ (ball p r)` except for countably many `r`.

The closed ball is the union of the open ball and the sphere of radius `r`. So the two
masses differ only when the sphere has positive mass, and `countable_sphere_pos` says this
happens for countably many `r`. No finiteness of `μ (ball p r)` is needed. -/
theorem countable_closedBall_ne_ball (μ : Measure X) [SFinite μ] (p : X) :
    {r : ℝ | μ (closedBall p r) ≠ μ (ball p r)}.Countable := by
  refine (countable_sphere_pos μ p).mono fun r hr => ?_
  simp only [mem_ofPred_eq] at hr ⊢
  refine pos_iff_ne_zero.2 fun h0 => hr (le_antisymm ?_ (measure_mono ball_subset_closedBall))
  calc μ (closedBall p r) = μ (ball p r ∪ sphere p r) := by rw [ball_union_sphere]
    _ ≤ μ (ball p r) + μ (sphere p r) := measure_union_le _ _
    _ = μ (ball p r) := by rw [h0, add_zero]

/-- **Radii with null spheres approach every radius from above.** Let `μ` be an s-finite
measure on a pseudometric space whose open sets are measurable, and `p` a point. For real
numbers `s < b` there is a strictly decreasing sequence `u` of radii in the open interval
`(s, b)`, tending to `s`, such that every sphere `{y : dist y p = u n}` is `μ`-null.

The radii with null sphere form the complement of the countable set of
`countable_sphere_pos`; a countable subset of `ℝ` has dense complement, and a dense set
contains a strictly decreasing sequence in `(s, b)` converging to `s`. -/
theorem exists_seq_null_sphere (μ : Measure X) [SFinite μ] (p : X) {s b : ℝ} (hsb : s < b) :
    ∃ u : ℕ → ℝ, StrictAnti u ∧ (∀ n, u n ∈ Ioo s b ∧ μ (sphere p (u n)) = 0) ∧
      Tendsto u atTop (nhds s) := by
  have hdense : Dense {r : ℝ | 0 < μ (sphere p r)}ᶜ :=
    (countable_sphere_pos μ p).dense_compl ℝ
  obtain ⟨u, hu, hmem, hlim⟩ := hdense.exists_seq_strictAnti_tendsto_of_lt hsb
  refine ⟨u, hu, fun n => ⟨(hmem n).1, ?_⟩, hlim⟩
  have h := (hmem n).2
  simpa [pos_iff_ne_zero] using h

end RicciFlow.MeasureTheory.ChargedSpheres
