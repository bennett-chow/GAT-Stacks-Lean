/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Sard's theorem when the source dimension is at most the target dimension

Source: DG Stacks, gauge theory, Sard-Smale, "Critical values"
(`gauge-theory/sard-smale/critical-values.html#sard`).

Let `U ⊆ ℝᵐ` be open and let `f : ℝᵐ → ℝⁿ` be differentiable at every point of `U`.
A point `p ∈ U` is *critical* if the derivative `Df(p) : ℝᵐ → ℝⁿ` is not surjective, and a
*critical value* is the image of a critical point. We prove:

* if `m ≤ n`, the set of critical values has Lebesgue measure zero in `ℝⁿ`
  (`volume_image_critical_eq_zero`);
* consequently its complement, the set of regular values, is dense in `ℝⁿ`
  (`dense_compl_image_critical`).

Here `ℝᵐ` is `EuclideanSpace ℝ (Fin m)` and Lebesgue measure is its `volume`.
Only differentiability on `U` is used. This is weaker than the `C¹` hypothesis in the
complex geometry plan (#242); the cited page itself treats smooth maps.

The proof has two cases.

* `m < n`. Every point is critical, since a linear map from `ℝᵐ` cannot reach all of `ℝⁿ`.
  A map differentiable on a set does not raise Hausdorff dimension
  (`DifferentiableOn.dimH_image_le` in Mathlib), so `f(U)` has Hausdorff dimension at most
  `m < n`. Then its `n`-dimensional Hausdorff measure vanishes, and Lebesgue measure on `ℝⁿ`
  is absolutely continuous with respect to that Hausdorff measure (both are additive Haar
  measures).
* `m = n`. A linear endomorphism of `ℝⁿ` is surjective exactly when its determinant is
  nonzero, so `det Df(p) = 0` at every critical point. Mathlib's fixed-dimension Sard lemma
  `MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` then gives measure zero.

The case `m > n` is **not** claimed here. The book gives the smooth argument for all dimensions,
following Milnor's induction. For `m > n` the Morse–Sard theorem also has a finite-regularity
version with `k > m - n`; Milnor's smooth induction does not directly give it (on the stratum where
derivatives through order `j` vanish, a chart defined by an order-`j` derivative of a `Cᵏ` map is
only `C^{k-j}`). Both extensions lie outside this file.
-/

open MeasureTheory Module NNReal

namespace RicciFlow.Analysis.SardLowDim

/-- A subset `s` of `ℝⁿ` whose Hausdorff dimension is strictly less than `n` has Lebesgue
measure zero. The `n`-dimensional Hausdorff measure of `s` is zero because `dimH s < n`, and
Lebesgue measure is absolutely continuous with respect to it, since on `ℝⁿ` both are additive
Haar measures. -/
theorem volume_eq_zero_of_dimH_lt {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : dimH s < n) : volume s = 0 := by
  have h0 : (μH[((n : ℝ≥0) : ℝ)] : Measure (EuclideanSpace ℝ (Fin n))) s = 0 :=
    hausdorffMeasure_of_dimH_lt (d := (n : ℝ≥0)) (by simpa using hs)
  rw [NNReal.coe_natCast] at h0
  have hac : (volume : Measure (EuclideanSpace ℝ (Fin n))) ≪ μH[(n : ℝ)] :=
    Measure.absolutelyContinuous_isAddHaarMeasure _ _
  exact hac h0

/-- A continuous linear endomorphism `A` of a finite-dimensional real normed space that is not
surjective has determinant `det A = 0`. Indeed `det A ≠ 0` makes `A` invertible, hence onto. -/
theorem det_eq_zero_of_not_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : E →L[ℝ] E} (hA : ¬Function.Surjective A) : A.det = 0 := by
  by_contra h
  apply hA
  have hu : IsUnit (A : E →ₗ[ℝ] E) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
  rw [LinearMap.isUnit_iff_range_eq_top, LinearMap.range_eq_top] at hu
  exact hu

/-- **Sard's theorem for `m ≤ n`.** Let `U ⊆ ℝᵐ` be open and `f : ℝᵐ → ℝⁿ` differentiable on
`U`, with `m ≤ n`. The set of critical values
`f({p ∈ U | Df(p) is not surjective})` has Lebesgue measure zero in `ℝⁿ`.

Openness of `U` makes `fderiv ℝ f p` the true derivative of `f` at each `p ∈ U`.
For `m < n` the image of all of `U` already has measure zero, by Hausdorff dimension.
For `m = n` the derivative at a critical point has determinant zero, and Mathlib's
fixed-dimension Sard lemma applies. The case `m > n` is not covered. -/
theorem volume_image_critical_eq_zero {m n : ℕ} (hmn : m ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : DifferentiableOn ℝ f U) :
    volume (f '' {p | p ∈ U ∧ ¬Function.Surjective (fderiv ℝ f p)}) = 0 := by
  rcases hmn.lt_or_eq with hlt | rfl
  · -- `m < n`: the critical values lie in a set of Hausdorff dimension at most `m < n`.
    apply volume_eq_zero_of_dimH_lt
    calc dimH (f '' {p | p ∈ U ∧ ¬Function.Surjective (fderiv ℝ f p)})
        ≤ dimH {p | p ∈ U ∧ ¬Function.Surjective (fderiv ℝ f p)} :=
          (hf.mono fun p hp => hp.1).dimH_image_le
      _ ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin m))) := dimH_mono (Set.subset_univ _)
      _ = m := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
      _ < n := by exact_mod_cast hlt
  · -- `m = n`: at a critical point the Jacobian determinant vanishes.
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f' := fderiv ℝ f)
    · intro p hp
      exact ((hf p hp.1).differentiableAt (hU.mem_nhds hp.1)).hasFDerivAt.hasFDerivWithinAt
    · intro p hp
      exact det_eq_zero_of_not_surjective hp.2

/-- **Regular values are dense when `m ≤ n`.** Under the hypotheses of
`volume_image_critical_eq_zero`, the complement of the set of critical values is dense in `ℝⁿ`.
A set of Lebesgue measure zero has empty interior, because Lebesgue measure gives every
nonempty open set positive measure. -/
theorem dense_compl_image_critical {m n : ℕ} (hmn : m ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} (hf : DifferentiableOn ℝ f U) :
    Dense (f '' {p | p ∈ U ∧ ¬Function.Surjective (fderiv ℝ f p)})ᶜ :=
  interior_eq_empty_iff_dense_compl.1
    (Measure.interior_eq_empty_of_null (volume_image_critical_eq_zero hmn hU hf))

end RicciFlow.Analysis.SardLowDim
