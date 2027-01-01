/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EuclideanFlow
import RicciFlow.Bamler.MetricFlow.TangentFlow
import RicciFlow.Bamler.MetricFlow.InstantMixingFamily
import RicciFlow.Bamler.MetricFlow.SupportConcentration

/-!
# The Euclidean flow is its own tangent flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Example 3.48
(the Euclidean flow `euclideanFlow n I`, with heat kernels `N(x, 2(t - s) I)`) and
Definition 6.22 (tangent flows, with the density condition of Remark 6.23).

At a point `x₀ ∈ ℝⁿ` at a time `t₀`, the pair of the past of the Euclidean flow has the
conjugate heat kernel `ν_{x₀,t₀;s} = N(x₀, 2(t₀ - s) I)`. Its parabolic rescaling by `c` about
`(x₀, t₀)` is the pair of the past of the origin at time `0`, by the dilation `x ↦ c (x - x₀)` and
the time map `s ↦ c² (s - t₀)`: the dilation is an exact isometry of the rescaled slices, and it
carries every heat kernel `N(y, 2τ I)` to `N(c (y - x₀), 2c²τ I)`
(`gaussianHeatMeasure_map_smul_sub`). This is the self-similarity of the Gaussian shrinking
soliton (`isAEIsometricOn_rescaledPointedPair_gaussianPastPair`).

The pair of the past `gaussianPastPair n` of the origin is not itself in `𝔽^*_{(-∞,0]}`: it is not
defined at the terminal time `0`. The tangent flow is its one-point extension
`gaussianSoliton n` over `(-∞, 0]` (journal Remark 5.9, `exists_singletonExtension`), with a
singleton slice at `0`, all of `(-∞, 0]` as actual times, and `4n`-concentrated
(`exists_gaussianSoliton`). It is a chosen representative; every pair over `(-∞, 0]` with a
singleton slice at `0` whose restriction is almost-always isometric to `gaussianPastPair n` is a
tangent flow as well (`euclideanFlow_isTangentFlowAlong_of_eventually`).

The almost-always isometries are assembled from three general constructions on metric flow
pairs: a flow isometry carrying the distinguished probabilities
(`MetricFlowPair.aeIsometryOfFlowIsometry`), restriction to a common window
(`MetricFlowPair.AEIsometry.restrictWindow`), and restriction in two steps
(`MetricFlowPair.restrictRestrictIsometry`).

Main results:
* `tangentDistance_euclideanFlow_eq_zero`: at every point, scale and depth, the tangent distance
  of the Euclidean flow from any pair over `(-∞, 0]` whose restriction is almost-always isometric
  to `gaussianPastPair n` vanishes (`pastTangentDistance_euclideanFlow_eq_zero`).
* `euclideanFlow_isTangentFlowAlong_gaussianSoliton`: if the time domain contains `(-∞, t₀]`,
  the Gaussian soliton is a tangent flow at every point at time `t₀` along EVERY sequence of
  nonzero scales.
* `euclideanFlow_isTangentFlowAt_gaussianSoliton`: if the time domain contains some
  `[t₀ - δ, t₀]`, the Gaussian soliton is a tangent flow at every point at time `t₀`, along every
  sequence of scales tending to infinity
  (`euclideanFlow_isTangentFlowAlong_gaussianSoliton_of_tendsto`).
* `euclideanFlow_isTangentFlowAtInfinity_gaussianSoliton`: it is also the tangent flow at
  infinity.
* `euclideanFlow_univ_isTangentFlowAlong_gaussianSoliton`: over all times, the Gaussian soliton
  is a tangent flow at every point of space-time along every sequence of nonzero scales.

The density condition of Definition 6.22 (journal Remark 6.23) holds because the windows
`[t₀ - T/λ_k², t₀]` lie in the time domain. A substantive consumer of journal Theorem 6.24 is
`EuclideanFlowTangentLimitExample`.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

noncomputable section

namespace ProbabilityTheory

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Parabolic scaling of heat kernels.** The dilation `z ↦ c (z - x₀)` carries the heat measure
`N(a, 2τ I)` to `N(c (a - x₀), 2c²τ I)`. -/
theorem gaussianHeatMeasure_map_smul_sub (τ c : ℝ≥0) (a x₀ : E) :
    (gaussianHeatMeasure τ a).map (fun z => (c : ℝ) • (z - x₀)) =
      gaussianHeatMeasure (c ^ 2 * τ) ((c : ℝ) • (a - x₀)) := by
  unfold gaussianHeatMeasure
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  have hs : Real.sqrt (2 * ((c ^ 2 * τ : ℝ≥0) : ℝ)) = (c : ℝ) * Real.sqrt (2 * τ) := by
    push_cast
    rw [show 2 * ((c : ℝ) ^ 2 * τ) = (c : ℝ) ^ 2 * (2 * τ) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq c.coe_nonneg]
  rw [hs, mul_smul, smul_sub, smul_add, smul_sub]
  abel

end Dilation

variable {ι : Type*} [Fintype ι]

/-- A heat measure of positive elapsed time charges every nonempty open set. -/
theorem isOpenPosMeasure_gaussianHeatMeasure {τ : ℝ≥0} (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) :
    (gaussianHeatMeasure τ x).IsOpenPosMeasure := by
  have h2 : (2 * τ : ℝ≥0) ≠ 0 := by positivity
  have : ∀ i, (gaussianReal (x i) (2 * τ)).IsOpenPosMeasure := fun i =>
    (gaussianReal_absolutelyContinuous' (x i) h2).isOpenPosMeasure
  rw [gaussianHeatMeasure_eq_map_pi]
  exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (WithLp.toLp_surjective 2)

/-- A heat measure of positive elapsed time has full support. -/
theorem support_gaussianHeatMeasure {τ : ℝ≥0} (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) :
    (gaussianHeatMeasure τ x).support = univ :=
  have := isOpenPosMeasure_gaussianHeatMeasure hτ x
  Measure.support_eq_univ

end ProbabilityTheory

namespace Bamler

variable {n : ℕ}

section Slices

variable (n) in
/-- Every slice of the Euclidean flow is its own intrinsic support: the strictly backward heat
kernels have full support. -/
theorem sliceSupport_euclideanFlow (I : Set ℝ) (s : I) :
    (euclideanFlow n I).sliceSupport s = univ := by
  refine eq_univ_of_forall fun y => ?_
  simp only [MetricFlow.sliceSupport, mem_iInter]
  intro t hst x
  exact eq_univ_iff_forall.mp
    (support_gaussianHeatMeasure (Real.toNNReal_pos.mpr (sub_pos.mpr hst)) x) y

/-- The parabolic dilation `x ↦ c (x - x₀)` of `ℝⁿ`, an isometry from the metric scaled by `c`. -/
def euclideanDilation (c : ℝ≥0) [NeZero c] (x₀ : EuclideanSpace ℝ (Fin n)) :
    ScaledMetric c (EuclideanSpace ℝ (Fin n)) ≃ᵢ EuclideanSpace ℝ (Fin n) where
  toFun y := (c : ℝ) • (y.val - x₀)
  invFun z := ScaledMetric.mk (x₀ + (c : ℝ)⁻¹ • z)
  left_inv y := by
    have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
    ext1
    simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv z := by
    have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
    simp [smul_smul, mul_inv_cancel₀ hc]
  isometry_toFun := Isometry.of_dist_eq fun y y' => by
    rw [ScaledMetric.dist_def, dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg c.coe_nonneg]

@[simp] theorem euclideanDilation_apply (c : ℝ≥0) [NeZero c] (x₀ : EuclideanSpace ℝ (Fin n))
    (y : ScaledMetric c (EuclideanSpace ℝ (Fin n))) :
    euclideanDilation c x₀ y = (c : ℝ) • (y.val - x₀) := rfl

variable (n) in
/-- The support slices of the Euclidean flow are all of `ℝⁿ`. -/
def euclideanSupportEquiv (I : Set ℝ) (s : I) :
    (euclideanFlow n I).supportFlow.Slice s ≃ᵢ EuclideanSpace ℝ (Fin n) :=
  (euclideanFlow n I).supportFlowSliceEquiv (sliceSupport_euclideanFlow n I s)

/-- The support kernels of the Euclidean flow are the heat measures. -/
theorem map_euclideanSupportEquiv_kernel {I : Set ℝ} {s t : I} (hst : s ≤ t)
    (y : (euclideanFlow n I).supportFlow.Slice t) :
    ((euclideanFlow n I).supportFlow.kernel s t hst y).map (euclideanSupportEquiv n I s) =
      gaussianHeatMeasure (Real.toNNReal ((t : ℝ) - s)) (euclideanSupportEquiv n I t y) :=
  (euclideanFlow n I).supportFlow_map_kernel s t hst y

/-- The support rows of the backward kernels of the Euclidean flow are the heat measures. -/
theorem map_euclideanSupportEquiv_supportKernelProbability {I : Set ℝ} {s t : I} (hst : s < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((euclideanFlow n I).supportKernelProbability s t hst x :
        Measure ((euclideanFlow n I).supportFlow.Slice s)).map (euclideanSupportEquiv n I s) =
      gaussianHeatMeasure (Real.toNNReal ((t : ℝ) - s)) x :=
  (euclideanFlow n I).map_supportKernelProbability s t hst x

/-- Measures on a support slice of the Euclidean flow agree once their images in `ℝⁿ` agree. -/
theorem measure_ext_of_map_euclideanSupportEquiv {I : Set ℝ} {s : I}
    {μ ν : Measure ((euclideanFlow n I).supportFlow.Slice s)}
    (h : μ.map (euclideanSupportEquiv n I s) = ν.map (euclideanSupportEquiv n I s)) : μ = ν :=
  (euclideanSupportEquiv n I s).isometry.isClosedEmbedding.measurableEmbedding.map_injective h

/-- The parabolic dilation `x ↦ c (x - x₀)` from a support slice of the Euclidean flow, scaled
by `c`, onto a support slice of another Euclidean flow. -/
def euclideanSupportDilation {I J : Set ℝ} (c : ℝ≥0) [NeZero c] (x₀ : EuclideanSpace ℝ (Fin n))
    (s : I) (s' : J) :
    ScaledMetric c ((euclideanFlow n I).supportFlow.Slice s) ≃ᵢ
      (euclideanFlow n J).supportFlow.Slice s' :=
  (ScaledMetric.congr c (euclideanSupportEquiv n I s)).trans ((euclideanDilation c x₀).trans
    (euclideanSupportEquiv n J s').symm)

/-- In `ℝⁿ`, the support dilation is `y ↦ c (y - x₀)`. -/
theorem euclideanSupportEquiv_euclideanSupportDilation {I J : Set ℝ} (c : ℝ≥0) [NeZero c]
    (x₀ : EuclideanSpace ℝ (Fin n)) (s : I) (s' : J)
    (y : ScaledMetric c ((euclideanFlow n I).supportFlow.Slice s)) :
    euclideanSupportEquiv n J s' (euclideanSupportDilation c x₀ s s' y) =
      (c : ℝ) • (euclideanSupportEquiv n I s y.val - x₀) := by
  simp [euclideanSupportDilation]

private theorem toNNReal_sq_mul {c : ℝ≥0} {a b : ℝ} (h : b = (c : ℝ) ^ 2 * a) :
    c ^ 2 * Real.toNNReal a = Real.toNNReal b := by
  rw [h, Real.toNNReal_mul (sq_nonneg _), ← NNReal.coe_pow, Real.toNNReal_coe]

private theorem comp_euclideanSupportDilation {I J : Set ℝ} (c : ℝ≥0) [NeZero c]
    (x₀ : EuclideanSpace ℝ (Fin n)) (s : I) (s' : J) :
    (euclideanSupportEquiv n J s' ∘ euclideanSupportDilation c x₀ s s') ∘ ScaledMetric.mk =
      (fun w : EuclideanSpace ℝ (Fin n) => (c : ℝ) • (w - x₀)) ∘ euclideanSupportEquiv n I s := by
  funext y
  exact euclideanSupportEquiv_euclideanSupportDilation c x₀ s s' (ScaledMetric.mk y)

/-- **Kernel transport by the dilation.** If `t' - s' = c² (t - s)`, the dilation carries the
rescaled support kernel `ν_{y;s}` to the support kernel `ν_{c (y - x₀);s'}`. -/
theorem map_euclideanSupportDilation_kernel {I J : Set ℝ} (c : ℝ≥0) [NeZero c]
    (x₀ : EuclideanSpace ℝ (Fin n)) {s t : I} (hst : s ≤ t) {s' t' : J} (hst' : s' ≤ t')
    (h : (t' : ℝ) - s' = (c : ℝ) ^ 2 * ((t : ℝ) - s))
    (y : (euclideanFlow n I).supportFlow.Slice t) :
    (((euclideanFlow n I).supportFlow.kernel s t hst y).map ScaledMetric.mk).map
        (euclideanSupportDilation c x₀ s s') =
      (euclideanFlow n J).supportFlow.kernel s' t' hst'
        (euclideanSupportDilation c x₀ t t' (ScaledMetric.mk y)) := by
  have hd := (euclideanSupportDilation (n := n) c x₀ s s').continuous.measurable
  have he := (euclideanSupportEquiv n J s').continuous.measurable
  apply measure_ext_of_map_euclideanSupportEquiv
  rw [map_euclideanSupportEquiv_kernel, Measure.map_map he hd,
    Measure.map_map (he.comp hd) ScaledMetric.measurable_mk, comp_euclideanSupportDilation,
    ← Measure.map_map (by fun_prop) (euclideanSupportEquiv n I s).continuous.measurable,
    map_euclideanSupportEquiv_kernel, gaussianHeatMeasure_map_smul_sub, toNNReal_sq_mul h,
    euclideanSupportEquiv_euclideanSupportDilation]

/-- **Probability transport by the dilation.** If `t' - s' = c² (t - s)` and
`x' = c (x - x₀)`, the dilation carries the rescaled support row `ν_{x;s}` to `ν_{x';s'}`. -/
theorem map_euclideanSupportDilation_supportKernelProbability {I J : Set ℝ} (c : ℝ≥0)
    [NeZero c] (x₀ : EuclideanSpace ℝ (Fin n)) {s t : I} (hst : s < t) {s' t' : J}
    (hst' : s' < t') (h : (t' : ℝ) - s' = (c : ℝ) ^ 2 * ((t : ℝ) - s))
    (x x' : EuclideanSpace ℝ (Fin n)) (hx : x' = (c : ℝ) • (x - x₀)) :
    (((euclideanFlow n I).supportKernelProbability s t hst x :
        Measure ((euclideanFlow n I).supportFlow.Slice s)).map ScaledMetric.mk).map
        (euclideanSupportDilation c x₀ s s') =
      ((euclideanFlow n J).supportKernelProbability s' t' hst' x' :
        Measure ((euclideanFlow n J).supportFlow.Slice s')) := by
  have hd := (euclideanSupportDilation (n := n) c x₀ s s').continuous.measurable
  have he := (euclideanSupportEquiv n J s').continuous.measurable
  apply measure_ext_of_map_euclideanSupportEquiv
  rw [map_euclideanSupportEquiv_supportKernelProbability, Measure.map_map he hd,
    Measure.map_map (he.comp hd) ScaledMetric.measurable_mk, comp_euclideanSupportDilation,
    ← Measure.map_map (by fun_prop) (euclideanSupportEquiv n I s).continuous.measurable,
    map_euclideanSupportEquiv_supportKernelProbability, gaussianHeatMeasure_map_smul_sub,
    toNNReal_sq_mul h, hx]

end Slices

namespace MetricFlowPair

variable {K₁ K₂ : Set ℝ}

/-- An almost-always isometry of pairs restricts to an almost-always isometry of their
restrictions to any common window `W`, defined at the times of `W` where it was defined. -/
def AEIsometry.restrictWindow {P : MetricFlowPair.{u} K₁} {Q : MetricFlowPair.{u} K₂}
    (φ : AEIsometry P Q) {W : Set ℝ} (h₁ : W ⊆ K₁) (h₂ : W ⊆ K₂) :
    AEIsometry (P.restrict h₁) (Q.restrict h₂) where
  times := W ∩ φ.times
  subset_left _ ht := ⟨ht.1, φ.subset_left ht.2⟩
  subset_right _ ht := ⟨ht.1, φ.subset_right ht.2⟩
  null_left := by
    refine measure_mono_null ?_ φ.null_left
    exact fun _ ht => ⟨ht.1.2, fun h => ht.2 ⟨ht.1.1, h⟩⟩
  null_right := by
    refine measure_mono_null ?_ φ.null_right
    exact fun _ ht => ⟨ht.1.2, fun h => ht.2 ⟨ht.1.1, h⟩⟩
  iso :=
    { slice := fun t => φ.iso.slice ⟨t, t.2.2⟩
      map_kernel := fun s t hst x => φ.iso.map_kernel ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ hst x }
  map_probability t := φ.map_probability ⟨t, t.2.2⟩

/-- Restricting a pair twice is almost-always isometric to restricting it once, by the
identity of every slice. -/
def restrictRestrictIsometry (P : MetricFlowPair.{u} K₁) {J W : Set ℝ} (hJ : J ⊆ K₁)
    (hW : W ⊆ J) : AEIsometry ((P.restrict hJ).restrict hW) (P.restrict (hW.trans hJ)) where
  times := W ∩ P.times
  subset_left _ ht := ⟨ht.1, hW ht.1, ht.2⟩
  subset_right := subset_rfl
  null_left := measure_mono_null (fun _ ht => (ht.2 ⟨ht.1.1, ht.1.2.2⟩).elim) measure_empty
  null_right := measure_mono_null (fun _ ht => (ht.2 ht.1).elim) measure_empty
  iso :=
    { slice := fun _ => IsometryEquiv.refl _
      map_kernel := fun s t hst x => by
        change (P.flow.kernel ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ hst x).map id = _
        rw [Measure.map_id]
        rfl }
  map_probability t := by
    change (P.conjugate.probability ⟨t, t.2.2⟩ : Measure (P.flow.Slice ⟨t, t.2.2⟩)).map id = _
    rw [Measure.map_id]
    rfl

/-- A flow isometry from the flow of a pair onto the flow of a second pair at the same times,
carrying the distinguished probabilities, is an almost-always isometry onto the restriction of
the second pair to the ambient time set of the first, defined at every actual time of the
first. -/
def aeIsometryOfFlowIsometry (P : MetricFlowPair.{u} K₁) (Q : MetricFlowPair.{u} K₂)
    (hK : K₁ ⊆ K₂) (hPQ : P.times ⊆ Q.times)
    (φ : MetricFlow.FlowIsometry P.flow (Q.flow.restrict hPQ))
    (hφ : ∀ t : P.times, (P.conjugate.probability t : Measure (P.flow.Slice t)).map (φ.slice t) =
      (Q.conjugate.probability ⟨t, hPQ t.2⟩ : Measure (Q.flow.Slice ⟨t, hPQ t.2⟩))) :
    AEIsometry P (Q.restrict hK) where
  times := P.times
  subset_left := subset_rfl
  subset_right _ ht := ⟨P.subset ht, hPQ ht⟩
  null_left := by rw [Set.sdiff_self, measure_empty]
  null_right := by
    refine measure_mono_null ?_ P.null_compl
    exact fun _ ht => ⟨ht.1.1, ht.2⟩
  iso :=
    { slice := fun t => φ.slice ⟨t, t.2⟩
      map_kernel := fun s t hst x => φ.map_kernel ⟨s, s.2⟩ ⟨t, t.2⟩ hst x }
  map_probability t := hφ ⟨t, t.2⟩

end MetricFlowPair

section Rescale

variable (n) in
/-- The pair of the past of the origin at time `0` of the Euclidean flow over `(-∞, 0]`, with the
conjugate heat kernel `N(0, -2s I)` at every time `s < 0` (journal Example 3.48). -/
abbrev gaussianPastPair : MetricFlowPair.{0} (Iic (0 : ℝ) ∩ Iic 0) :=
  (euclideanFlow n (Iic (0 : ℝ))).pointedPastPair ⟨0, mem_Iic.mpr le_rfl⟩
    (0 : EuclideanSpace ℝ (Fin n))

variable {I : Set ℝ} (t₀ : I) (x₀ : EuclideanSpace ℝ (Fin n)) (c : ℝ≥0) [NeZero c]

/-- The rescaled closed past of `t₀` lies in `(-∞, 0]`. -/
theorem MetricFlow.shiftTimes_inter_Iic_subset_Iic :
    MetricFlow.parabolicTimes (I ∩ Iic (t₀ : ℝ)) c (-((c : ℝ) ^ 2 * t₀)) ⊆ Iic 0 := by
  intro t' ht'
  have h : (t₀ : ℝ) + t' / (c : ℝ) ^ 2 ∈ I ∩ Iic (t₀ : ℝ) := MetricFlow.mem_shiftTimes.mp ht'
  have hneg : t' / (c : ℝ) ^ 2 ≤ 0 := (add_le_iff_nonpos_right _).mp h.2.out
  by_contra hc
  exact (not_lt.mpr hneg) (div_pos (not_le.mp hc) MetricFlow.sq_scale_pos)

/-- The rescaled closed past of `t₀` lies in the ambient time set `(-∞, 0] ∩ (-∞, 0]` of the pair
of the past of the origin at time `0`. -/
theorem shiftTimes_inter_Iic_subset_gaussianPastPair :
    MetricFlow.parabolicTimes (I ∩ Iic (t₀ : ℝ)) c (-((c : ℝ) ^ 2 * t₀)) ⊆
      Iic (0 : ℝ) ∩ Iic 0 := fun _ ht =>
  ⟨MetricFlow.shiftTimes_inter_Iic_subset_Iic t₀ c ht,
    MetricFlow.shiftTimes_inter_Iic_subset_Iic t₀ c ht⟩

/-- The actual times of the rescaled pair of the past are negative. -/
theorem euclideanRescaledPast_times_subset :
    ((euclideanFlow n I).rescaledPointedPair t₀ x₀ c).times ⊆ (gaussianPastPair n).times := by
  intro t' ht'
  have h : (t₀ : ℝ) + t' / (c : ℝ) ^ 2 ∈ I ∩ Iio (t₀ : ℝ) := MetricFlow.mem_shiftTimes.mp ht'
  have hneg : t' / (c : ℝ) ^ 2 < 0 := (add_lt_iff_neg_left _).mp h.2.out
  have ht : t' < 0 := by
    by_contra hc
    exact (not_le.mpr hneg) (div_nonneg (not_lt.mp hc) (sq_nonneg _))
  exact ⟨ht.le, ht⟩

/-- **The rescaled pair of the past is the Gaussian pair, on flows.** The dilations
`x ↦ c (x - x₀)` of the slices form a flow isometry from the parabolic rescaling by `c` about
`(x₀, t₀)` of the pair of the past of `x₀` onto the pair of the past of the origin at time `0`. -/
def euclideanRescaledPastFlowIso :
    MetricFlow.FlowIsometry ((euclideanFlow n I).rescaledPointedPair t₀ x₀ c).flow
      ((gaussianPastPair n).flow.restrict (euclideanRescaledPast_times_subset t₀ x₀ c)) where
  slice t' := euclideanSupportDilation c x₀
    (⟨MetricFlow.parabolicPreTime t', (MetricFlow.parabolicPreTime t').2.1⟩ : I)
    (⟨t', (euclideanRescaledPast_times_subset t₀ x₀ c t'.2).1⟩ : Iic (0 : ℝ))
  map_kernel s' t' hst y := by
    have h := ((euclideanFlow n I).pointedPastPair t₀ x₀).flow.parabolicRescale_kernel_apply c
      (-((c : ℝ) ^ 2 * t₀)) hst y.val
    change ((euclideanFlow n I).rescaledPointedPair t₀ x₀ c).flow.kernel s' t' hst y = _ at h
    rw [h]
    exact map_euclideanSupportDilation_kernel (I := I) (J := Iic (0 : ℝ)) c x₀
      (s := ⟨MetricFlow.parabolicPreTime s', (MetricFlow.parabolicPreTime s').2.1⟩)
      (t := ⟨MetricFlow.parabolicPreTime t', (MetricFlow.parabolicPreTime t').2.1⟩) _ _
      (MetricFlow.sub_parabolicTimes s' t') y.val

/-- **The rescaled pair of the past is the Gaussian pair, on probabilities.** The dilation
carries the rescaled conjugate heat kernel `N(x₀, 2(t₀ - s) I)` at the rescaled time `t'` to
`N(0, -2t' I)`. -/
theorem map_euclideanRescaledPastFlowIso_probability
    (t' : ((euclideanFlow n I).rescaledPointedPair t₀ x₀ c).times) :
    (((euclideanFlow n I).rescaledPointedPair t₀ x₀ c).conjugate.probability t' :
        Measure (((euclideanFlow n I).rescaledPointedPair t₀ x₀ c).flow.Slice t')).map
        ((euclideanRescaledPastFlowIso t₀ x₀ c).slice t') =
      ((gaussianPastPair n).conjugate.probability
        ⟨t', euclideanRescaledPast_times_subset t₀ x₀ c t'.2⟩ :
        Measure ((gaussianPastPair n).flow.Slice
          ⟨t', euclideanRescaledPast_times_subset t₀ x₀ c t'.2⟩)) := by
  have hc : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c)
  have ht : (((⟨0, mem_Iic.mpr le_rfl⟩ : Iic (0 : ℝ))) : ℝ) - t' =
      (c : ℝ) ^ 2 * ((t₀ : ℝ) - MetricFlow.parabolicPreTime t') := by
    change (0 : ℝ) - t' =
      (c : ℝ) ^ 2 * ((t₀ : ℝ) - ((t' : ℝ) - -((c : ℝ) ^ 2 * t₀)) / (c : ℝ) ^ 2)
    field_simp
    ring
  exact map_euclideanSupportDilation_supportKernelProbability (I := I) (J := Iic (0 : ℝ)) c x₀
    (s := ⟨MetricFlow.parabolicPreTime t', (MetricFlow.parabolicPreTime t').2.1⟩) (t := t₀)
    (MetricFlow.parabolicPreTime t').2.2
    (s' := ⟨t', (euclideanRescaledPast_times_subset t₀ x₀ c t'.2).1⟩)
    (t' := ⟨0, mem_Iic.mpr le_rfl⟩) (euclideanRescaledPast_times_subset t₀ x₀ c t'.2).2 ht x₀ 0
    (by simp)

/-- **Self-similarity of the Gaussian soliton (journal Example 3.48).** The parabolic rescaling
by any `c > 0` about `(x₀, t₀)` of the pair of the past of a point `x₀` of the Euclidean flow is
almost-always isometric, at every one of its actual times, to the pair of the past of the origin
at time `0`, restricted to the rescaled closed past. The isometry is `x ↦ c (x - x₀)` with time
`s ↦ c² (s - t₀)`. -/
theorem isAEIsometricOn_rescaledPointedPair_gaussianPastPair :
    ((euclideanFlow n I).rescaledPointedPair t₀ x₀ c).IsAEIsometricOn
      ((gaussianPastPair n).restrict (shiftTimes_inter_Iic_subset_gaussianPastPair t₀ c))
      ((euclideanFlow n I).rescaledPointedPair t₀ x₀ c).times :=
  ⟨MetricFlowPair.aeIsometryOfFlowIsometry _ _ _ (euclideanRescaledPast_times_subset t₀ x₀ c)
    (euclideanRescaledPastFlowIso t₀ x₀ c) (map_euclideanRescaledPastFlowIso_probability t₀ x₀ c),
    subset_rfl⟩

end Rescale

section Soliton

/-- The variance of the Gaussian conjugate heat kernel at time `t < 0` is `4n (0 - t)`. -/
private theorem variance_gaussianPastPair (t : (gaussianPastPair n).times) :
    (gaussianPastPair n).conjugate.variance t =
      ENNReal.ofReal (4 * n * ((0 : ℝ) - t)) := by
  let μ : Measure ((euclideanFlow n (Iic (0 : ℝ))).supportFlow.Slice ⟨t, t.2.1⟩) :=
    (euclideanFlow n (Iic (0 : ℝ))).supportKernelProbability ⟨t, t.2.1⟩ ⟨0, mem_Iic.mpr le_rfl⟩
      t.2.2 (0 : EuclideanSpace ℝ (Fin n))
  have hμ : μ.map (euclideanSupportEquiv n (Iic (0 : ℝ)) ⟨t, t.2.1⟩) =
      gaussianHeatMeasure (Real.toNNReal ((0 : ℝ) - t)) 0 :=
    map_euclideanSupportEquiv_supportKernelProbability _ _
  refine (metricVariance_map_isometry μ μ
    (euclideanSupportEquiv n (Iic (0 : ℝ)) ⟨t, t.2.1⟩).isometry).symm.trans ?_
  rw [hμ, metricVariance_gaussianHeatMeasure, edist_self, finrank_euclideanSpace_fin,
    Real.coe_toNNReal _ (sub_nonneg.mpr t.2.2.out.le)]
  simp

variable (n) in
/-- **The Gaussian soliton in `𝔽^*_{(-∞,0]}`** (journal Remark 5.9): a metric flow pair over
`(-∞, 0]`, defined at every time, with a singleton slice at `0`, `4n`-concentrated, whose
restriction to the closed past is almost-always isometric to the pair of the past of the origin
at time `0` of the Euclidean flow, at every negative time. -/
theorem exists_gaussianSoliton : ∃ Q : MetricFlowPair.{0} (Iic (0 : ℝ)),
    Q.times = Iic 0 ∧ Q.HasSingletonSlice 0 ∧ Q.flow.IsHConcentrated (4 * n) ∧
      ∃ φ : MetricFlowPair.AEIsometry (gaussianPastPair n)
        (Q.restrict (inter_subset_left : Iic (0 : ℝ) ∩ Iic 0 ⊆ Iic 0)),
        φ.times = (gaussianPastPair n).times := by
  have hlt : ∀ t ∈ (gaussianPastPair n).times, t < 0 := fun _ ht => ht.2
  have hI : Iic (0 : ℝ) ⊆ insert 0 (Iic (0 : ℝ) ∩ Iic 0) := fun t ht => Or.inr ⟨ht, ht⟩
  obtain ⟨Q, hQ, hs, hφ, -, hc⟩ := MetricFlowPair.exists_singletonExtension (gaussianPastPair n)
    0 hlt inter_subset_left hI (mem_Iic.mpr le_rfl)
  have h4n : ((4 * n : ℝ≥0) : ℝ) = 4 * n := by push_cast; ring
  refine ⟨Q, ?_, hs, (hc _).mpr ⟨?_, fun t => ?_⟩, hφ⟩
  · rw [hQ]
    ext t
    constructor
    · rintro (rfl | ht)
      · exact mem_Iic.mpr le_rfl
      · exact ht.1
    · intro ht
      rcases (mem_Iic.mp ht).eq_or_lt with h | h
      · exact Or.inl h
      · exact Or.inr ⟨ht, h⟩
  · exact MetricFlow.IsHConcentrated.restrict _ (MetricFlow.IsHConcentrated.supportFlow _
      (euclideanFlow_isHConcentrated n _ h4n.ge)) inter_subset_left
  · rw [variance_gaussianPastPair, h4n]

variable (n) in
/-- **The Gaussian shrinking soliton** as a metric flow pair over `(-∞, 0]` in `𝔽^*_{(-∞,0]}`:
the one-point extension at time `0` of the pair of the past of the origin at time `0` of the
Euclidean flow (`exists_gaussianSoliton`).

This chosen representative is not itself stated to be a metric soliton (journal Definition 3.42):
its time set contains `0`, and it is known only up to an almost-always isometry. The metric
soliton statement is made for the Euclidean flow over `(-∞, 0)` with the conjugate heat kernel of
the origin at time `0` (`isMetricSoliton_gaussianShrinker`, `EuclideanFlowSoliton`). -/
def gaussianSoliton : MetricFlowPair.{0} (Iic (0 : ℝ)) := (exists_gaussianSoliton n).choose

/-- The Gaussian soliton is defined at every time of `(-∞, 0]`. -/
theorem gaussianSoliton_times : (gaussianSoliton n).times = Iic 0 :=
  (exists_gaussianSoliton n).choose_spec.1

/-- The Gaussian soliton has a singleton slice at `0`: it lies in `𝔽^*_{(-∞,0]}`. -/
theorem hasSingletonSlice_gaussianSoliton : (gaussianSoliton n).HasSingletonSlice 0 :=
  (exists_gaussianSoliton n).choose_spec.2.1

/-- The Gaussian soliton is `4n`-concentrated. -/
theorem gaussianSoliton_isHConcentrated : (gaussianSoliton n).flow.IsHConcentrated (4 * n) :=
  (exists_gaussianSoliton n).choose_spec.2.2.1

/-- The restriction of the Gaussian soliton to the closed past is almost-always isometric to the
pair of the past of the origin at time `0`, at every negative time. -/
theorem isAEIsometricOn_gaussianSoliton :
    (gaussianPastPair n).IsAEIsometricOn
      ((gaussianSoliton n).restrict (inter_subset_left : Iic (0 : ℝ) ∩ Iic 0 ⊆ Iic 0))
      (gaussianPastPair n).times := by
  obtain ⟨φ, hφ⟩ := (exists_gaussianSoliton n).choose_spec.2.2.2
  exact ⟨φ, hφ.symm.subset⟩

end Soliton

section Tangent

variable {I : Set ℝ}

/-- **The tangent distances of the Euclidean flow vanish** (journal Definition 6.22). If the
restriction of a pair `Q` over `(-∞, 0]` to the closed past is almost-always isometric to the pair
of the past of the origin at time `0`, then at every point `x₀` at every time `t₀`, every scale
`c` and every depth `T`, the rescaled pair of the past of `x₀` is at intrinsic distance `0` from
`Q` on their common window. -/
theorem tangentDistance_euclideanFlow_eq_zero {Q : MetricFlowPair.{0} (Iic (0 : ℝ))}
    (hQ : (gaussianPastPair n).IsAEIsometricOn
      (Q.restrict (inter_subset_left : Iic (0 : ℝ) ∩ Iic 0 ⊆ Iic 0)) ∅)
    (t₀ : I) (x₀ : EuclideanSpace ℝ (Fin n)) (c : ℝ≥0) [NeZero c] (T : ℝ) :
    (euclideanFlow n I).tangentDistance t₀ x₀ Q c T = 0 := by
  obtain ⟨ψ, -⟩ := hQ
  have hWK := MetricFlow.tangentWindow_subset_domain I t₀ c T
  have hW0 := MetricFlow.tangentWindow_subset_Iic I t₀ c T
  have hK := shiftTimes_inter_Iic_subset_gaussianPastPair t₀ c
  obtain ⟨φ, -⟩ := isAEIsometricOn_rescaledPointedPair_gaussianPastPair t₀ x₀ c
  have h₁ : (((euclideanFlow n I).rescaledPointedPair t₀ x₀ c).restrict hWK).IsAEIsometricOn
      (((gaussianPastPair n).restrict hK).restrict hWK) ∅ :=
    ⟨φ.restrictWindow hWK hWK, empty_subset _⟩
  have h₂ : (((gaussianPastPair n).restrict hK).restrict hWK).IsAEIsometricOn
      ((gaussianPastPair n).restrict (hWK.trans hK)) ∅ :=
    ⟨MetricFlowPair.restrictRestrictIsometry _ hK hWK, empty_subset _⟩
  have h₃ : ((gaussianPastPair n).restrict (hWK.trans hK)).IsAEIsometricOn
      ((Q.restrict inter_subset_left).restrict (hWK.trans hK)) ∅ :=
    ⟨ψ.restrictWindow _ _, empty_subset _⟩
  have h₄ : ((Q.restrict inter_subset_left).restrict (hWK.trans hK)).IsAEIsometricOn
      (Q.restrict hW0) ∅ :=
    ⟨MetricFlowPair.restrictRestrictIsometry Q inter_subset_left (hWK.trans hK), empty_subset _⟩
  exact (h₁.trans (h₂.trans (h₃.trans h₄))).fDistance_eq_zero

/-- The past tangent distances of the pairs of the past of the Euclidean flow vanish at every
scale and depth. -/
theorem pastTangentDistance_euclideanFlow_eq_zero {Q : MetricFlowPair.{0} (Iic (0 : ℝ))}
    (hQ : (gaussianPastPair n).IsAEIsometricOn
      (Q.restrict (inter_subset_left : Iic (0 : ℝ) ∩ Iic 0 ⊆ Iic 0)) ∅)
    (t₀ : I) (x₀ : EuclideanSpace ℝ (Fin n)) (c : ℝ≥0) [NeZero c] (T : ℝ) :
    ((euclideanFlow n I).pointedPastPair t₀ x₀).pastTangentDistance t₀ Q c T = 0 :=
  tangentDistance_euclideanFlow_eq_zero hQ t₀ x₀ c T

/-- **Journal Definition 6.22 for the Euclidean flow, along given scales.** A pair `Q` over
`(-∞, 0]` with a singleton slice at `0`, whose restriction to the closed past is almost-always
isometric to the pair of the past of the origin at time `0`, is a tangent flow at every point at
time `t₀` along any nonzero scales whose windows `[t₀ - T/λ_k², t₀]` eventually lie in the time
domain. -/
theorem euclideanFlow_isTangentFlowAlong_of_eventually {Q : MetricFlowPair.{0} (Iic (0 : ℝ))}
    (hQ₀ : Q.HasSingletonSlice 0)
    (hQ : (gaussianPastPair n).IsAEIsometricOn
      (Q.restrict (inter_subset_left : Iic (0 : ℝ) ∩ Iic 0 ⊆ Iic 0)) ∅)
    (t₀ : I) (x₀ : EuclideanSpace ℝ (Fin n)) (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)]
    (hW : ∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, Icc ((t₀ : ℝ) - T / (scale k : ℝ) ^ 2) t₀ ⊆ I) :
    (euclideanFlow n I).IsTangentFlowAlong t₀ x₀ Q scale :=
  ⟨hQ₀, fun T _ => tendsto_const_nhds.congr fun k =>
    (tangentDistance_euclideanFlow_eq_zero hQ t₀ x₀ (scale k) T).symm,
    fun T hT => MetricFlow.tendsto_volume_diff_tangentWindow (hW T hT)⟩

private theorem isAEIsometricOn_gaussianSoliton_empty :
    (gaussianPastPair n).IsAEIsometricOn
      ((gaussianSoliton n).restrict (inter_subset_left : Iic (0 : ℝ) ∩ Iic 0 ⊆ Iic 0)) ∅ :=
  isAEIsometricOn_gaussianSoliton.mono (empty_subset _)

/-- **The Euclidean flow is its own tangent flow along every sequence of scales.** If the time
domain contains `(-∞, t₀]`, the Gaussian soliton is a tangent flow (journal Definition 6.22) of
the Euclidean flow at every point `x₀` at time `t₀`, along every sequence of nonzero scales. -/
theorem euclideanFlow_isTangentFlowAlong_gaussianSoliton (t₀ : I) (hI : Iic (t₀ : ℝ) ⊆ I)
    (x₀ : EuclideanSpace ℝ (Fin n)) (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)] :
    (euclideanFlow n I).IsTangentFlowAlong t₀ x₀ (gaussianSoliton n) scale :=
  euclideanFlow_isTangentFlowAlong_of_eventually hasSingletonSlice_gaussianSoliton
    isAEIsometricOn_gaussianSoliton_empty t₀ x₀ scale fun _ _ =>
      Eventually.of_forall fun _ _ hs => hI hs.2

private theorem eventually_div_sq_le {scale : ℕ → ℝ≥0}
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop) {T δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, T / (scale k : ℝ) ^ 2 ≤ δ := by
  filter_upwards [hscale.eventually (eventually_ge_atTop (max 1 (T / δ)))] with k hk
  have h1 : 1 ≤ (scale k : ℝ) := (le_max_left _ _).trans hk
  have h2 : T / δ ≤ (scale k : ℝ) := (le_max_right _ _).trans hk
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hδ] at h2
  have hs : (0 : ℝ) ≤ δ * scale k := by positivity
  calc T ≤ scale k * δ := h2
    _ = δ * scale k * 1 := by ring
    _ ≤ δ * scale k * scale k := mul_le_mul_of_nonneg_left h1 hs
    _ = δ * (scale k : ℝ) ^ 2 := by ring

/-- **The Euclidean flow is its own tangent flow along scales tending to infinity.** If the time
domain contains `[t₀ - δ, t₀]` for some `δ > 0`, the Gaussian soliton is a tangent flow (journal
Definition 6.22) of the Euclidean flow at every point `x₀` at time `t₀`, along every sequence of
nonzero scales tending to infinity. -/
theorem euclideanFlow_isTangentFlowAlong_gaussianSoliton_of_tendsto (t₀ : I) {δ : ℝ}
    (hδ : 0 < δ) (hI : Icc ((t₀ : ℝ) - δ) t₀ ⊆ I) (x₀ : EuclideanSpace ℝ (Fin n))
    {scale : ℕ → ℝ≥0} [∀ k, NeZero (scale k)]
    (hscale : Tendsto (fun k => (scale k : ℝ)) atTop atTop) :
    (euclideanFlow n I).IsTangentFlowAlong t₀ x₀ (gaussianSoliton n) scale :=
  euclideanFlow_isTangentFlowAlong_of_eventually hasSingletonSlice_gaussianSoliton
    isAEIsometricOn_gaussianSoliton_empty t₀ x₀ scale fun _ _ =>
      (eventually_div_sq_le hscale hδ).mono fun _ hk _ hs =>
        hI ⟨(sub_le_sub_left hk _).trans hs.1, hs.2⟩

/-- **The Euclidean flow is its own tangent flow** (journal Example 3.48 and Definition 6.22).
If the time domain contains `[t₀ - δ, t₀]` for some `δ > 0`, the Gaussian soliton is a tangent
flow of the Euclidean flow at every point `x₀ ∈ ℝⁿ` at time `t₀`. -/
theorem euclideanFlow_isTangentFlowAt_gaussianSoliton (t₀ : I) {δ : ℝ} (hδ : 0 < δ)
    (hI : Icc ((t₀ : ℝ) - δ) t₀ ⊆ I) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (euclideanFlow n I).IsTangentFlowAt t₀ x₀ (gaussianSoliton n) := by
  have hs : ∀ k : ℕ, NeZero ((k : ℝ≥0) + 1) := fun k => ⟨by positivity⟩
  have hlim : Tendsto (fun k : ℕ => (((k : ℝ≥0) + 1 : ℝ≥0) : ℝ)) atTop atTop := by
    simp only [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  exact (euclideanFlow_isTangentFlowAlong_gaussianSoliton_of_tendsto t₀ hδ hI x₀ hlim
    |>.isTangentFlowAt hlim)

/-- **The tangent flow at infinity of the Euclidean flow is the Gaussian soliton** (journal
Definition 6.22). If the time domain contains `(-∞, t₀]`, the Gaussian soliton is a tangent flow
at infinity of the Euclidean flow, based at every point `x₀` at time `t₀`. -/
theorem euclideanFlow_isTangentFlowAtInfinity_gaussianSoliton (t₀ : I) (hI : Iic (t₀ : ℝ) ⊆ I)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    (euclideanFlow n I).IsTangentFlowAtInfinity t₀ x₀ (gaussianSoliton n) := by
  have hs : ∀ k : ℕ, NeZero ((k : ℝ≥0) + 1)⁻¹ := fun k => ⟨by positivity⟩
  have hlim : Tendsto (fun k : ℕ => ((((k : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simp only [NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => one_div _
  exact (euclideanFlow_isTangentFlowAlong_gaussianSoliton t₀ hI x₀ _).isTangentFlowAtInfinity hlim

/-- **Over all times, the Euclidean flow is its own tangent flow at every point of space-time
along every sequence of nonzero scales** (journal Example 3.48 and Definition 6.22). -/
theorem euclideanFlow_univ_isTangentFlowAlong_gaussianSoliton (t₀ : (univ : Set ℝ))
    (x₀ : EuclideanSpace ℝ (Fin n)) (scale : ℕ → ℝ≥0) [∀ k, NeZero (scale k)] :
    (euclideanFlow n univ).IsTangentFlowAlong t₀ x₀ (gaussianSoliton n) scale :=
  euclideanFlow_isTangentFlowAlong_gaussianSoliton t₀ (subset_univ _) x₀ scale

end Tangent

end Bamler
