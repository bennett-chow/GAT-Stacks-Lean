/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import RicciFlow.MeasureTheory.W1Coupling

/-! # Tail bounds for the transport cost and for `W₁`

Source: Differential Geometry Stacks, *metric-measure-spaces/transport*, section `#limits`.

Let `X` be a metric space with a σ-algebra, `o ∈ X` a base point and `R` a real number. The
**tail of a measure `μ` beyond radius `R`** is `∫ (d(x, o) - R)₊ dμ(x)`, where
`t₊ = max t 0` is the positive part. It measures how much mass sits far from `o`, weighted by
how far beyond `R` it sits. These estimates are the ingredients used to pass to limits in `W₁`:
a coupling's cost splits into a bounded part `min(d, 2R)` and two tails.

Pointwise inequalities (for all real `z`, `R` and points `x, y, o`):

* `max_dist_sub_two_mul_le`:
  `(d(x, y) - 2R)₊ ≤ (d(x, o) - R)₊ + (d(y, o) - R)₊`, by the triangle inequality;
* `ite_le_two_mul_max`: `z · 1{z > 2R} ≤ 2 (z - R)₊`; the constant `2` is sharp;
* `le_min_add_max`: `z ≤ min(z, 2R) + (z - 2R)₊`.

Integrated forms:

* `transportCost_le_truncated_add_tails`: if `π` couples `μ` and `ν`, then
  `∫ d dπ ≤ ∫ min(d, 2R) dπ + ∫ (d(·, o) - R)₊ dμ + ∫ (d(·, o) - R)₊ dν` in `[0, ∞]`;
* `W1_ne_top`: two probability measures with finite first moment about `o` are at finite
  `W₁`-distance;
* `integral_tail_le_integral_tail_add_W1` (tail transfer): for such measures,
  `∫ (d(·, o) - R)₊ dμ ≤ ∫ (d(·, o) - R)₊ dν + W₁(μ, ν)`.
-/

open MeasureTheory
open scoped ENNReal

namespace RicciFlow.MeasureTheory.W1Tails

open RicciFlow.MeasureTheory.W1Coupling

/-- **Splitting a long distance between two tails.** For points `x, y, o` and any real `R`,
`(d(x, y) - 2R)₊ ≤ (d(x, o) - R)₊ + (d(y, o) - R)₊`, where `t₊ = max t 0`.

The triangle inequality `d(x, y) ≤ d(x, o) + d(o, y)` gives
`d(x, y) - 2R ≤ (d(x, o) - R) + (d(y, o) - R)`, and each summand is at most its positive part;
the right side is also `≥ 0`. -/
theorem max_dist_sub_two_mul_le {X : Type*} [PseudoMetricSpace X] (x y o : X) (R : ℝ) :
    max (dist x y - 2 * R) 0 ≤ max (dist x o - R) 0 + max (dist y o - R) 0 := by
  have h := dist_triangle_right x y o
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  linarith [le_max_left (dist x o - R) 0, le_max_left (dist y o - R) 0]

/-- **A truncated value is controlled by a tail.** For real `z` and `R`,
`z · 1{z > 2R} ≤ 2 (z - R)₊`, where `1{z > 2R}` is `1` if `z > 2R` and `0` otherwise.

If `z > 2R` then `2(z - R) - z = z - 2R > 0`; otherwise the left side is `0 ≤ 2(z - R)₊`.
The constant `2` cannot be lowered: for `C < 2` take `R = 1`, `δ = (2 - C)/2` and `z = 2 + δ`;
then `z - C (z - R) = δ + 2δ² > 0`. -/
theorem ite_le_two_mul_max (z R : ℝ) : (if 2 * R < z then z else 0) ≤ 2 * max (z - R) 0 := by
  split_ifs with h
  · linarith [le_max_left (z - R) 0]
  · linarith [le_max_right (z - R) 0]

/-- **Truncation plus excess.** For real `z` and `R`, `z ≤ min(z, 2R) + (z - 2R)₊`
(with equality): if `z ≤ 2R` the minimum is `z`; otherwise it is `2R` and the excess is
`z - 2R`. -/
theorem le_min_add_max (z R : ℝ) : z ≤ min z (2 * R) + max (z - 2 * R) 0 := by
  rcases le_total z (2 * R) with h | h
  · rw [min_eq_left h]; linarith [le_max_right (z - 2 * R) 0]
  · rw [min_eq_right h]; linarith [le_max_left (z - 2 * R) 0]

variable {X : Type*} [MeasurableSpace X]

/-- Under a coupling `π` of `μ` and `ν`, integrating a function of the first coordinate
against `π` is integrating it against `μ` (the first marginal). The function only needs to be
a.e.-measurable for `μ`. -/
theorem lintegral_fst_of_isCoupling {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsCoupling μ ν π) {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    ∫⁻ p, g p.1 ∂π = ∫⁻ x, g x ∂μ := by
  rw [← hπ.1] at hg ⊢
  exact (lintegral_map' hg measurable_fst.aemeasurable).symm

/-- Under a coupling `π` of `μ` and `ν`, integrating a function of the second coordinate
against `π` is integrating it against `ν` (the second marginal). -/
theorem lintegral_snd_of_isCoupling {μ ν : Measure X} {π : Measure (X × X)}
    (hπ : IsCoupling μ ν π) {g : X → ℝ≥0∞} (hg : AEMeasurable g ν) :
    ∫⁻ p, g p.2 ∂π = ∫⁻ y, g y ∂ν := by
  rw [← hπ.2] at hg ⊢
  exact (lintegral_map' hg measurable_snd.aemeasurable).symm

/-- **Transport cost: bounded part plus two tails.** Let `π` couple `μ` and `ν`, `o ∈ X` and
`R ∈ ℝ`. Then, in `[0, ∞]`,
`∫ d(x, y) dπ ≤ ∫ min(d(x, y), 2R) dπ + ∫ (d(x, o) - R)₊ dμ + ∫ (d(y, o) - R)₊ dν`.
Here `ENNReal.ofReal t = t₊` already takes the positive part, and `ENNReal.ofReal (2R)` is
`0` when `R < 0`.

Pointwise, `d ≤ min(d, 2R) + (d - 2R)₊` (`le_min_add_max`) and
`(d(x, y) - 2R)₊ ≤ (d(x, o) - R)₊ + (d(y, o) - R)₊` (`max_dist_sub_two_mul_le`). The coupling
hypothesis turns the integrals of the two tails over `π` into integrals over the marginals
`μ` and `ν`. `OpensMeasurableSpace X` makes the tails measurable, which both that change of
measure and the additivity of the lower integral need. -/
theorem transportCost_le_truncated_add_tails [PseudoMetricSpace X] [OpensMeasurableSpace X]
    {μ ν : Measure X} {π : Measure (X × X)} (hπ : IsCoupling μ ν π) (o : X) (R : ℝ) :
    transportCost π ≤
      ∫⁻ p, min (edist p.1 p.2) (ENNReal.ofReal (2 * R)) ∂π +
        ∫⁻ x, ENNReal.ofReal (dist x o - R) ∂μ + ∫⁻ y, ENNReal.ofReal (dist y o - R) ∂ν := by
  set t : X → ℝ≥0∞ := fun x => ENNReal.ofReal (dist x o - R) with ht
  have htm : Measurable t :=
    ((continuous_id.dist continuous_const).sub continuous_const).measurable.ennreal_ofReal
  have hpt : ∀ p : X × X, edist p.1 p.2 ≤
      min (edist p.1 p.2) (ENNReal.ofReal (2 * R)) + t p.1 + t p.2 := by
    intro p
    have h1 := le_min_add_max (dist p.1 p.2) R
    have h2 := max_dist_sub_two_mul_le p.1 p.2 o R
    have h3 : dist p.1 p.2 ≤ min (dist p.1 p.2) (2 * R) + (dist p.1 o - R) ⊔ 0 +
        (dist p.2 o - R) ⊔ 0 := by linarith
    calc edist p.1 p.2 = ENNReal.ofReal (dist p.1 p.2) := edist_dist _ _
      _ ≤ ENNReal.ofReal (min (dist p.1 p.2) (2 * R) + (dist p.1 o - R) ⊔ 0 +
          (dist p.2 o - R) ⊔ 0) := ENNReal.ofReal_le_ofReal h3
      _ ≤ ENNReal.ofReal (min (dist p.1 p.2) (2 * R)) + ENNReal.ofReal ((dist p.1 o - R) ⊔ 0) +
          ENNReal.ofReal ((dist p.2 o - R) ⊔ 0) :=
        (ENNReal.ofReal_add_le).trans (add_le_add_left ENNReal.ofReal_add_le _)
      _ = min (edist p.1 p.2) (ENNReal.ofReal (2 * R)) + t p.1 + t p.2 := by
        simp [ht, edist_dist]
  calc transportCost π
      ≤ ∫⁻ p, min (edist p.1 p.2) (ENNReal.ofReal (2 * R)) + t p.1 + t p.2 ∂π :=
        lintegral_mono hpt
    _ = ∫⁻ p, min (edist p.1 p.2) (ENNReal.ofReal (2 * R)) ∂π + ∫⁻ p, t p.1 ∂π +
          ∫⁻ p, t p.2 ∂π := by
        have h1 : AEMeasurable (fun p : X × X => t p.1) π := (htm.comp measurable_fst).aemeasurable
        have h2 : AEMeasurable (fun p : X × X => t p.2) π := (htm.comp measurable_snd).aemeasurable
        rw [lintegral_add_right' _ h2, lintegral_add_right' _ h1]
    _ = _ := by
        rw [lintegral_fst_of_isCoupling hπ htm.aemeasurable,
          lintegral_snd_of_isCoupling hπ htm.aemeasurable]

/-- **Finite first moments give finite `W₁`.** If `μ` and `ν` are probability measures and
`x ↦ d(x, o)` is integrable for both (finite first moment about `o`), then `W₁(μ, ν) < ∞`.

The product coupling `μ ⊗ ν` (which needs total masses `1`) has cost
`∫ d(x, y) d(μ ⊗ ν) ≤ ∫ d(x, o) dμ + ∫ d(y, o) dν < ∞`, by the triangle inequality and the two
integrability hypotheses. -/
theorem W1_ne_top [PseudoMetricSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (o : X) (hμ : Integrable (fun x => dist x o) μ)
    (hν : Integrable (fun x => dist x o) ν) : W1 μ ν ≠ ⊤ := by
  have hc := isCoupling_prod μ ν
  set t : X → ℝ≥0∞ := fun x => ENNReal.ofReal (dist x o) with ht
  have htμ : AEMeasurable t μ := hμ.1.aemeasurable.ennreal_ofReal
  have htν : AEMeasurable t ν := hν.1.aemeasurable.ennreal_ofReal
  have hsnd : AEMeasurable (fun p : X × X => t p.2) (μ.prod ν) :=
    (hc.2 ▸ htν).comp_aemeasurable measurable_snd.aemeasurable
  refine ((W1_le_transportCost hc).trans_lt ?_).ne
  calc transportCost (μ.prod ν) ≤ ∫⁻ p, t p.1 + t p.2 ∂(μ.prod ν) := by
        refine lintegral_mono fun p => ?_
        simpa [ht, ← edist_dist, edist_comm o] using edist_triangle p.1 o p.2
    _ = ∫⁻ x, t x ∂μ + ∫⁻ y, t y ∂ν := by
        rw [lintegral_add_right' _ hsnd, lintegral_fst_of_isCoupling hc htμ,
          lintegral_snd_of_isCoupling hc htν]
    _ < ⊤ := by
        have hfin : ∀ m : Measure X, Integrable (fun x => dist x o) m → ∫⁻ x, t x ∂m < ⊤ :=
          fun m hm => (lintegral_mono fun x => by
            rw [ht, Real.enorm_eq_ofReal_abs]
            exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hm.2
        exact ENNReal.add_lt_top.2 ⟨hfin μ hμ, hfin ν hν⟩

/-- **Tail transfer.** Let `μ` and `ν` be probability measures with `x ↦ d(x, o)` integrable
for both. Then for every real `R`,
`∫ (d(x, o) - R)₊ dμ ≤ ∫ (d(x, o) - R)₊ dν + W₁(μ, ν)`,
with `W₁(μ, ν)` read as a real number through `ENNReal.toReal`; it is finite by `W1_ne_top`.

The test function `f(x) = (d(x, o) - R)₊` is `1`-Lipschitz and, since `f ≤ d(·, o) + |R|`
on spaces of mass `1`, integrable; weak duality (`sub_integral_le_W1`) gives
`∫ f dμ - ∫ f dν ≤ W₁(μ, ν)`. The integrability hypotheses are used for `f` and for the
finiteness of `W₁`, without which `toReal` would turn `∞` into `0`. -/
theorem integral_tail_le_integral_tail_add_W1 [PseudoMetricSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (o : X) (R : ℝ)
    (hμ : Integrable (fun x => dist x o) μ) (hν : Integrable (fun x => dist x o) ν) :
    ∫ x, max (dist x o - R) 0 ∂μ ≤
      ∫ x, max (dist x o - R) 0 ∂ν + (W1 μ ν).toReal := by
  have hf : LipschitzWith 1 fun x : X => max (dist x o - R) 0 := by
    refine LipschitzWith.max_const ?_ 0
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, sub_sub_sub_cancel_right, ← Real.dist_eq]
    simpa using (LipschitzWith.dist_left o).dist_le_mul x y
  have h := sub_integral_le_W1 μ ν _ hf (hμ.sub (integrable_const R)).pos_part
    (hν.sub (integrable_const R)).pos_part
  have h' := (ENNReal.ofReal_le_iff_le_toReal (W1_ne_top μ ν o hμ hν)).1 h
  linarith

end RicciFlow.MeasureTheory.W1Tails
