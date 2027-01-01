/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangentLimitExample
import RicciFlow.Bamler.MetricFlow.SelfSimilarMaps
import RicciFlow.Bamler.MetricFlow.SolitonEmptyExample

/-!
# The Gaussian shrinker is a metric soliton

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.48
(the Euclidean flow) and Definition 3.42 (metric solitons), through Proposition 3.43.

Over the negative times `(-∞, 0)`, take the Euclidean flow `euclideanFlow n (Iio 0)` with the
conjugate heat flow `μ_t = N(0, 2|t| I)`, the conjugate heat kernel of the origin at time `0`
(`gaussianShrinker`). This is the Gaussian shrinking soliton.
- The dilations `ψ_λ(x) = λ x`, `λ ∈ (0, 1]`, from the time-`t` slice to the time-`λ² t` slice
  satisfy Properties (a), (b) of journal Proposition 3.43 (`euclideanSelfSimilarMaps`). They
  scale distances by `λ`, are onto, and carry `N(x, 2(t - s) I)` to `N(λ x, 2λ²(t - s) I)`
  (`gaussianHeatMeasure_map_smul_sub`).
- The Gaussian conjugate heat flow is invariant under them (`isInvariant_gaussianShrinker`).
- By the reverse direction of Proposition 3.43, the Euclidean flow with this conjugate heat flow
  is a metric soliton, and it is the only invariant conjugate heat flow
  (`isMetricSoliton_gaussianShrinker`).

## The chosen tangent flow `gaussianSoliton`

`gaussianSoliton n` (`EuclideanFlowTangent`) is a metric flow pair over `(-∞, 0]`, chosen from the
existential statement of journal Remark 5.9. No metric soliton statement is made for it here:
- `IsMetricSoliton` concerns a flow over soliton times, which exclude the terminal time `0`; only
  a restriction to `(-∞, 0)` could qualify.
- The chosen representative is known only up to an almost-always isometry with the past of the
  origin (`isAEIsometricOn_gaussianSoliton`). That isometry identifies the intrinsic supports of
  the slices. A metric soliton needs surjective isometries of the whole slices, with the kernel
  law at every point.

Its negative-time data are, through that isometry, the Euclidean flow with the conjugate heat
kernel of the origin at time `0`, which over `(-∞, 0)` is the metric soliton of this file.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

noncomputable section

namespace Bamler

open MetricFlowPair.EuclideanTangentLimit

variable (n : ℕ)

/-- Relabelling a slice of the Euclidean flow along an equal time is the identity of `ℝⁿ`. -/
theorem euclideanFlow_sliceCongr {I : Set ℝ} {s t : I} (h : s = t)
    (x : (euclideanFlow n I).Slice s) :
    ((euclideanFlow n I).sliceCongr h x : EuclideanSpace ℝ (Fin n)) = x := by
  subst h
  rfl

/-- **The self-similar slice maps of the Gaussian shrinker** (journal Proposition 3.43 (a), (b)):
the dilations `ψ_λ(x) = λ x` from the time-`t` slice to the time-`λ² t` slice of the Euclidean flow
over `(-∞, 0)`. -/
def euclideanSelfSimilarMaps :
    MetricFlow.SelfSimilarMaps isSolitonTimes_Iio (euclideanFlow n (Iio (0 : ℝ))) where
  map c _ _ _ := fun x : EuclideanSpace ℝ (Fin n) => (c : ℝ) • x
  dist_map c _ _ _ := by
    rintro (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))
    change dist ((c : ℝ) • x) ((c : ℝ) • y) = c * dist x y
    rw [dist_smul₀, Real.norm_of_nonneg c.coe_nonneg]
  surjective c hc0 _ _ := by
    rintro (y : EuclideanSpace ℝ (Fin n))
    refine ⟨(c : ℝ)⁻¹ • y, ?_⟩
    change (c : ℝ) • ((c : ℝ)⁻¹ • y) = y
    rw [smul_smul, mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hc0.ne'), one_smul]
  map_kernel c _ _ s t hst := by
    rintro (x : EuclideanSpace ℝ (Fin n))
    have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.mpr (Subtype.coe_le_coe.mpr hst)
    have hcts : (0 : ℝ) ≤ (c : ℝ) ^ 2 * t - (c : ℝ) ^ 2 * s := by
      rw [← mul_sub]
      exact mul_nonneg (sq_nonneg _) hts
    change (gaussianHeatMeasure (Real.toNNReal ((t : ℝ) - s)) x).map (fun z => (c : ℝ) • z) =
      gaussianHeatMeasure (Real.toNNReal ((c : ℝ) ^ 2 * t - (c : ℝ) ^ 2 * s)) ((c : ℝ) • x)
    have h := gaussianHeatMeasure_map_smul_sub (Real.toNNReal ((t : ℝ) - s)) c x 0
    simp only [sub_zero] at h
    rw [h]
    congr 1
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ hts, Real.coe_toNNReal _ hcts]
    ring
  comp c₁ c₂ h₁0 h₁1 h₂0 h₂1 t := by
    rintro (x : EuclideanSpace ℝ (Fin n))
    have h := euclideanFlow_sliceCongr n
      (isSolitonTimes_Iio.scaledTime_mul c₁ c₂ h₁0 h₁1 h₂0 h₂1 t) (((c₁ * c₂ : ℝ≥0) : ℝ) • x)
    refine Eq.trans ?_ h.symm
    change (c₁ : ℝ) • ((c₂ : ℝ) • x) = ((c₁ * c₂ : ℝ≥0) : ℝ) • x
    rw [smul_smul, NNReal.coe_mul]

/-- The maps of `euclideanSelfSimilarMaps` are the dilations `x ↦ λ x`. -/
theorem euclideanSelfSimilarMaps_map (c : ℝ≥0) (hc0 : 0 < c) (hc1 : c ≤ 1) (t : Iio (0 : ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanSelfSimilarMaps n).map c hc0 hc1 t x = ((c : ℝ) • x : EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- **The Gaussian shrinker**: the conjugate heat flow `μ_t = N(0, 2|t| I)` of the Euclidean flow
over `(-∞, 0)`, the conjugate heat kernel of the origin at time `0` (journal Example 3.48). -/
abbrev gaussianShrinker : (euclideanFlow n (Iio (0 : ℝ))).ConjugateHeatFlow :=
  gaussianConjugate n (Iio 0) 0 0 fun _ hs => le_of_lt hs

/-- The measures of the Gaussian shrinker are `N(0, 2|t| I)`. -/
theorem gaussianShrinker_probability (t : Iio (0 : ℝ)) :
    ((gaussianShrinker n).probability t : Measure ((euclideanFlow n (Iio (0 : ℝ))).Slice t)) =
      gaussianHeatMeasure (Real.toNNReal (-(t : ℝ))) (0 : EuclideanSpace ℝ (Fin n)) := by
  change gaussianHeatMeasure (Real.toNNReal (0 - (t : ℝ))) (0 : EuclideanSpace ℝ (Fin n)) = _
  rw [zero_sub]

/-- **The Gaussian shrinker is self-similar**: `(ψ_λ)_* μ_t = μ_{λ² t}` for the dilations
`ψ_λ(x) = λ x`. -/
theorem isInvariant_gaussianShrinker :
    (euclideanSelfSimilarMaps n).IsInvariant (gaussianShrinker n) := by
  intro c _ _ t
  have ht : (0 : ℝ) ≤ -(t : ℝ) := neg_nonneg.mpr (le_of_lt t.2)
  have hct : (0 : ℝ) ≤ -((c : ℝ) ^ 2 * t) := by
    rw [← mul_neg]
    exact mul_nonneg (sq_nonneg _) ht
  change (gaussianHeatMeasure (Real.toNNReal (0 - (t : ℝ))) (0 : EuclideanSpace ℝ (Fin n))).map
      (fun z => (c : ℝ) • z) =
    gaussianHeatMeasure (Real.toNNReal (0 - (c : ℝ) ^ 2 * t)) (0 : EuclideanSpace ℝ (Fin n))
  have h := gaussianHeatMeasure_map_smul_sub (Real.toNNReal (0 - (t : ℝ))) c
    (0 : EuclideanSpace ℝ (Fin n)) 0
  simp only [sub_zero, smul_zero] at h
  rw [h]
  congr 1
  apply NNReal.eq
  rw [zero_sub, zero_sub, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ ht,
    Real.coe_toNNReal _ hct]
  ring

/-- **The Gaussian shrinker is a metric soliton** (journal Definition 3.42, Example 3.48). The
Euclidean flow over `(-∞, 0)` with the conjugate heat flow `μ_t = N(0, 2|t| I)` is a metric soliton,
and `μ` is the only conjugate heat flow invariant under the dilations `ψ_λ(x) = λ x`. -/
theorem isMetricSoliton_gaussianShrinker :
    (euclideanFlow n (Iio (0 : ℝ))).IsMetricSoliton (gaussianShrinker n) ∧
      ∀ ν : (euclideanFlow n (Iio (0 : ℝ))).ConjugateHeatFlow,
        (euclideanSelfSimilarMaps n).IsInvariant ν → ν = gaussianShrinker n := by
  have h4n : ((4 * n : ℝ≥0) : ℝ) = 4 * n := by push_cast; ring
  have hF : (euclideanFlow n (Iio (0 : ℝ))).IsHConcentrated (4 * n) :=
    euclideanFlow_isHConcentrated n _ h4n.ge
  have hne : Nonempty ((euclideanFlow n (Iio (0 : ℝ))).Slice ⟨-1, by norm_num⟩) :=
    ⟨(0 : EuclideanSpace ℝ (Fin n))⟩
  obtain ⟨μ, -, huniq⟩ := (euclideanSelfSimilarMaps n).existsUnique_isInvariant hF hne
  have hinv := isInvariant_gaussianShrinker n
  refine ⟨(euclideanSelfSimilarMaps n).isMetricSoliton_of_isInvariant hF hne hinv,
    fun ν hν => ?_⟩
  rw [huniq ν hν, huniq _ hinv]

end Bamler

end
