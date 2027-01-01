/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometryRescaling
import RicciFlow.Bamler.MetricFlow.PairSingletonSlice
import RicciFlow.MeasureTheory.Measure.SupportMap
import RicciFlow.MeasureTheory.Measure.RealAffinePreimage
import RicciFlow.Bamler.MetricFlow.PairRescalingDeprecated

/-!
# Time shift and parabolic rescaling of metric flow pairs

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 6.8
(text before Definition 6.22): for `T ∈ ℝ` and `λ > 0`, `X^{-T,λ}` is the time shift by `-T`
followed by parabolic rescaling by `λ`. A point of `X_t` corresponds to a point of
`X^{-T,λ}_{λ²(t-T)}`, and a conjugate heat flow is transported by `μ^{-T,λ}_{λ²(t-T)} := μ_t`.

The flow level is `MetricFlow.parabolicRescale F c t₀` (journal Lemma 3.4, with distances
multiplied by `c`), whose time map is `t ↦ c² t + t₀`. The journal operation `X^{-T,λ}` is the
case `c = λ`, `t₀ = -λ² T`, recorded here as `MetricFlow.shiftRescale` and
`MetricFlowPair.shiftRescale`. This file supplies:

* the pair-level rescaling `MetricFlowPair.parabolicRescale` over the ambient
  `parabolicTimes I c t₀`, with actual times, null complement and full support proved;
* exact time-domain transformations (`mem_parabolicTimes`, `parabolicTimes_eq_image`,
  `parabolicTimes_Icc`, `volume_parabolicTimes`, the journal form `mem_shiftTimes`);
* the slice identification `parabolicPostEquiv` of `X_t` with the rescaled slice at
  `c² t + t₀`, its exact distance factor, and the exact kernel and probability transport
  equations at the corresponding times;
* compatibility with pair restriction, as a definitional equality.

The intrinsic distance scaling law is in `PairRescalingDistance`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

section Times

variable {I J : Set ℝ} {c : ℝ≥0} {t₀ : ℝ}

/-- Membership in the rescaled time set: the parabolic preimage lies in the original set. -/
theorem mem_parabolicTimes {t' : ℝ} :
    t' ∈ parabolicTimes I c t₀ ↔ (t' - t₀) / (c : ℝ) ^ 2 ∈ I := Iff.rfl

/-- Rescaled time sets are monotone. -/
theorem parabolicTimes_mono (h : I ⊆ J) : parabolicTimes I c t₀ ⊆ parabolicTimes J c t₀ :=
  preimage_mono h

/-- Rescaling commutes with intersections, definitionally. -/
theorem parabolicTimes_inter :
    parabolicTimes (I ∩ J) c t₀ = parabolicTimes I c t₀ ∩ parabolicTimes J c t₀ := rfl

/-- Rescaling commutes with differences, definitionally. -/
theorem parabolicTimes_diff :
    parabolicTimes (I \ J) c t₀ = parabolicTimes I c t₀ \ parabolicTimes J c t₀ := rfl

/-- The empty time set rescales to the empty time set. -/
@[simp] theorem parabolicTimes_empty : parabolicTimes (∅ : Set ℝ) c t₀ = ∅ := rfl

variable [NeZero c]

/-- An original time lies in a set exactly when its rescaled time `c² t + t₀` lies in the
rescaled set. -/
theorem add_mem_parabolicTimes_iff {t : ℝ} :
    (c : ℝ) ^ 2 * t + t₀ ∈ parabolicTimes I c t₀ ↔ t ∈ I := by
  rw [mem_parabolicTimes, add_sub_cancel_right,
    mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne']

/-- The rescaled time set is the image of the original one under `t ↦ c² t + t₀`. -/
theorem parabolicTimes_eq_image (I : Set ℝ) :
    parabolicTimes I c t₀ = (fun t => (c : ℝ) ^ 2 * t + t₀) '' I := by
  ext t'
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    change (c : ℝ) ^ 2 * (((t' : ℝ) - t₀) / (c : ℝ) ^ 2) + t₀ = t'
    rw [mul_div_cancel₀ _ (sq_scale_pos (c := c)).ne', sub_add_cancel]
  · rintro ⟨t, ht, rfl⟩
    exact add_mem_parabolicTimes_iff.mpr ht

/-- A singleton time rescales to the singleton of its rescaled time. -/
theorem parabolicTimes_singleton (a : ℝ) :
    parabolicTimes {a} c t₀ = {(c : ℝ) ^ 2 * a + t₀} := by
  rw [parabolicTimes_eq_image, image_singleton]

/-- Inserting a time commutes with rescaling. -/
theorem parabolicTimes_insert (a : ℝ) (I : Set ℝ) :
    parabolicTimes (insert a I) c t₀ = insert ((c : ℝ) ^ 2 * a + t₀) (parabolicTimes I c t₀) := by
  rw [parabolicTimes_eq_image, parabolicTimes_eq_image, image_insert_eq]

/-- A closed time window rescales to the closed window between the rescaled endpoints. -/
theorem parabolicTimes_Icc (a b : ℝ) :
    parabolicTimes (Icc a b) c t₀ = Icc ((c : ℝ) ^ 2 * a + t₀) ((c : ℝ) ^ 2 * b + t₀) := by
  ext t'
  rw [mem_parabolicTimes, mem_Icc, mem_Icc, le_div_iff₀ (sq_scale_pos (c := c)),
    div_le_iff₀ (sq_scale_pos (c := c))]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- A closed past half-line rescales to the closed past half-line of the rescaled endpoint. -/
theorem parabolicTimes_Iic (b : ℝ) :
    parabolicTimes (Iic b) c t₀ = Iic ((c : ℝ) ^ 2 * b + t₀) := by
  ext t'
  rw [mem_parabolicTimes, mem_Iic, mem_Iic, div_le_iff₀ (sq_scale_pos (c := c))]
  constructor <;> intro h <;> linarith

omit [NeZero c] in
/-- The parabolic preimage map, written as an affine map. -/
private theorem parabolicPre_eq (t₀ : ℝ) :
    (fun t' : ℝ => (t' - t₀) / (c : ℝ) ^ 2) =
      fun t' => ((c : ℝ) ^ 2)⁻¹ * t' + -(t₀ / (c : ℝ) ^ 2) := by
  funext t'
  rw [sub_div, div_eq_inv_mul, sub_eq_add_neg]

/-- Rescaling multiplies Lebesgue measure by `c²`. -/
theorem volume_parabolicTimes (I : Set ℝ) :
    volume (parabolicTimes I c t₀) = ENNReal.ofReal ((c : ℝ) ^ 2) * volume I := by
  rw [parabolicTimes, parabolicPre_eq, Real.volume_preimage_affine (inv_ne_zero
    (sq_scale_pos (c := c)).ne'), inv_inv, abs_of_pos (sq_scale_pos (c := c))]

/-- Rescaling preserves null measurability for Lebesgue measure. -/
theorem nullMeasurableSet_parabolicTimes {I : Set ℝ} (hI : NullMeasurableSet I volume) :
    NullMeasurableSet (parabolicTimes I c t₀) volume := by
  rw [parabolicTimes, parabolicPre_eq]
  exact Real.nullMeasurableSet_preimage_affine (inv_ne_zero (sq_scale_pos (c := c)).ne') _ hI

/-- Rescaled null sets are null. -/
theorem volume_parabolicTimes_eq_zero {I : Set ℝ} (hI : volume I = 0) :
    volume (parabolicTimes I c t₀) = 0 := by
  rw [volume_parabolicTimes, hI, mul_zero]

end Times

section JournalTimes

variable {I : Set ℝ} {c : ℝ≥0} [NeZero c] {T : ℝ}

/-- In the journal convention `t₀ = -c² T`, the rescaled time of `t` is `c² (t - T)`. -/
theorem coe_parabolicPostTime_shift (t : I) :
    (parabolicPostTime (c := c) (t₀ := -((c : ℝ) ^ 2 * T)) t : ℝ) = (c : ℝ) ^ 2 * (t - T) := by
  rw [coe_parabolicPostTime]
  ring

/-- In the journal convention `t₀ = -c² T`, a rescaled time `t'` comes from the original time
`T + t' / c²`. -/
theorem mem_shiftTimes {t' : ℝ} :
    t' ∈ parabolicTimes I c (-((c : ℝ) ^ 2 * T)) ↔ T + t' / (c : ℝ) ^ 2 ∈ I := by
  rw [mem_parabolicTimes, sub_neg_eq_add, add_div, mul_div_cancel_left₀ _
    (sq_scale_pos (c := c)).ne', add_comm]

/-- In the journal convention the rescaled time set is the image under `t ↦ c² (t - T)`. -/
theorem shiftTimes_eq_image (I : Set ℝ) :
    parabolicTimes I c (-((c : ℝ) ^ 2 * T)) = (fun t => (c : ℝ) ^ 2 * (t - T)) '' I := by
  rw [parabolicTimes_eq_image]
  congr 1
  funext t
  ring

/-- In the journal convention the window `[T - S / c², T]` rescales to `[-S, 0]`. -/
theorem shiftTimes_Icc (S : ℝ) :
    parabolicTimes (Icc (T - S / (c : ℝ) ^ 2) T) c (-((c : ℝ) ^ 2 * T)) = Icc (-S) 0 := by
  rw [parabolicTimes_Icc, mul_sub, mul_div_cancel₀ _ (sq_scale_pos (c := c)).ne']
  congr 1 <;> ring

/-- In the journal convention the window `[T - S / c², T]` lies in the original time set exactly
when `[-S, 0]` lies in the rescaled time set; this is the forward implication. -/
theorem Icc_subset_shiftTimes {I : Set ℝ} (S : ℝ) (hW : Icc (T - S / (c : ℝ) ^ 2) T ⊆ I) :
    Icc (-S) 0 ⊆ parabolicTimes I c (-((c : ℝ) ^ 2 * T)) := by
  rw [← shiftTimes_Icc (c := c) (T := T) S]
  exact parabolicTimes_mono hW

/-- In the journal convention the base time `T` is sent to `0`. -/
theorem shiftTimes_singleton : parabolicTimes {T} c (-((c : ℝ) ^ 2 * T)) = {0} := by
  rw [parabolicTimes_singleton, add_neg_cancel]

end JournalTimes

section Flow

variable {I : Set ℝ} (F : MetricFlow.{u} I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)

/-- The journal operation `X^{-T,λ}`: the time shift by `-T` followed by the parabolic
rescaling by `λ = c`, so that `X_t` corresponds to the slice at time `c² (t - T)`. -/
abbrev shiftRescale (F : MetricFlow.{u} I) (T : ℝ) (c : ℝ≥0) [NeZero c] :
    MetricFlow.{u} (parabolicTimes I c (-((c : ℝ) ^ 2 * T))) :=
  F.parabolicRescale c (-((c : ℝ) ^ 2 * T))

/-- The identification of the original slice at `t` with the rescaled slice at the
corresponding time `c² t + t₀`; it multiplies distances by `c`. -/
def parabolicPostEquiv (t : I) :
    F.Slice t ≃ᵐ (F.parabolicRescale c t₀).Slice (parabolicPostTime t) :=
  (F.sliceCongr (parabolicPreTime_postTime (c := c) (t₀ := t₀) t).symm).toHomeomorph
    |>.toMeasurableEquiv.trans (F.parabolicRescaleEquiv c t₀ (parabolicPostTime t))

/-- The slice identification at corresponding times multiplies extended distances by `c`. -/
@[simp] theorem edist_parabolicPostEquiv (t : I) (x y : F.Slice t) :
    edist (F.parabolicPostEquiv c t₀ t x) (F.parabolicPostEquiv c t₀ t y) =
      c * edist x y := by
  change c * edist (F.sliceCongr _ x) (F.sliceCongr _ y) = _
  rw [IsometryEquiv.edist_eq]

/-- The slice identification at corresponding times multiplies distances by `c`. -/
@[simp] theorem dist_parabolicPostEquiv (t : I) (x y : F.Slice t) :
    dist (F.parabolicPostEquiv c t₀ t x) (F.parabolicPostEquiv c t₀ t y) =
      c * dist x y := by
  change c * dist (F.sliceCongr _ x) (F.sliceCongr _ y) = _
  rw [IsometryEquiv.dist_eq]

/-- The slice identification at corresponding times is continuous. -/
theorem continuous_parabolicPostEquiv (t : I) : Continuous (F.parabolicPostEquiv c t₀ t) :=
  ScaledMetric.continuous_mk.comp (F.sliceCongr _).continuous

/-- The inverse slice identification at corresponding times is continuous. -/
theorem continuous_parabolicPostEquiv_symm (t : I) :
    Continuous (F.parabolicPostEquiv c t₀ t).symm :=
  (F.sliceCongr _).symm.continuous.comp ScaledMetric.continuous_val

/-- Order of rescaled times is the order of original times. -/
theorem parabolicPostTime_le_parabolicPostTime {s t : I} (hst : s ≤ t) :
    parabolicPostTime (c := c) (t₀ := t₀) s ≤ parabolicPostTime t :=
  (parabolicTimeOrderIso I c t₀).monotone hst

/-- Exact kernel transport at corresponding times: the rescaled conjugate heat kernel based at
the image of `x ∈ X_t` is the pushforward of the original kernel `ν_{x;s}`. -/
theorem parabolicRescale_kernel_postTime {s t : I} (hst : s ≤ t) (x : F.Slice t) :
    (F.parabolicRescale c t₀).kernel (parabolicPostTime s) (parabolicPostTime t)
        (parabolicPostTime_le_parabolicPostTime c t₀ hst) (F.parabolicPostEquiv c t₀ t x) =
      (F.kernel s t hst x).map (F.parabolicPostEquiv c t₀ s) := by
  change _ = (F.kernel s t hst x).map
    (F.parabolicRescaleEquiv c t₀ (parabolicPostTime s) ∘ F.sliceCongr _)
  rw [← Measure.map_map (MeasurableEquiv.measurable _) (F.sliceCongr _).continuous.measurable,
    map_sliceCongr_kernel F _ (parabolicPreTime_postTime (c := c) (t₀ := t₀) t).symm hst
      (parabolicPreTime_le_iff.mpr (parabolicPostTime_le_parabolicPostTime c t₀ hst))]
  exact F.parabolicRescale_kernel_apply c t₀ _ _

/-- Exact kernel transport at corresponding times, for the probability-measure rows. -/
theorem parabolicRescale_kernelProbability_postTime {s t : I} (hst : s ≤ t) (x : F.Slice t) :
    (F.parabolicRescale c t₀).kernelProbability (parabolicPostTime s) (parabolicPostTime t)
        (parabolicPostTime_le_parabolicPostTime c t₀ hst) (F.parabolicPostEquiv c t₀ t x) =
      (F.kernelProbability s t hst x).map (F.parabolicPostEquiv c t₀ s) := by
  apply Subtype.ext
  exact F.parabolicRescale_kernel_postTime c t₀ hst x

/-- Transport a probability on a slice to an equal time, by the slice relabelling. -/
theorem ConjugateHeatFlow.map_sliceCongr_probability (μ : F.ConjugateHeatFlow) {s t : I}
    (h : s = t) :
    (μ.probability s : Measure (F.Slice s)).map (F.sliceCongr h) =
      (μ.probability t : Measure (F.Slice t)) := by
  subst h
  change (μ.probability s : Measure (F.Slice s)).map id = _
  rw [Measure.map_id]

/-- Exact probability transport at corresponding times: `μ^{c,t₀}_{c² t + t₀} = μ_t`
transported by the slice identification. -/
theorem ConjugateHeatFlow.parabolicRescale_probability_postTime (μ : F.ConjugateHeatFlow)
    (t : I) :
    ((μ.parabolicRescale F c t₀).probability (parabolicPostTime t) :
        Measure ((F.parabolicRescale c t₀).Slice (parabolicPostTime t))) =
      (μ.probability t : Measure (F.Slice t)).map (F.parabolicPostEquiv c t₀ t) := by
  rw [ConjugateHeatFlow.parabolicRescale_probability, ProbabilityMeasure.toMeasure_map]
  change _ = (μ.probability t : Measure (F.Slice t)).map
    (F.parabolicRescaleEquiv c t₀ (parabolicPostTime t) ∘ F.sliceCongr _)
  rw [← Measure.map_map (MeasurableEquiv.measurable _) (F.sliceCongr _).continuous.measurable,
    μ.map_sliceCongr_probability F]

/-- Pulling the rescaled probability back along the slice identification recovers `μ_t`. -/
theorem ConjugateHeatFlow.map_symm_parabolicRescale_probability_postTime
    (μ : F.ConjugateHeatFlow) (t : I) :
    ((μ.parabolicRescale F c t₀).probability (parabolicPostTime t) :
        Measure ((F.parabolicRescale c t₀).Slice (parabolicPostTime t))).map
        (F.parabolicPostEquiv c t₀ t).symm =
      (μ.probability t : Measure (F.Slice t)) := by
  rw [μ.parabolicRescale_probability_postTime F c t₀ t, Measure.map_map
    (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  simp

/-- Rescaling preserves full support of the distinguished probabilities. -/
theorem ConjugateHeatFlow.support_parabolicRescale (μ : F.ConjugateHeatFlow)
    (hμ : ∀ t, (μ.probability t : Measure (F.Slice t)).support = univ)
    (t' : parabolicTimes I c t₀) :
    ((μ.parabolicRescale F c t₀).probability t' :
      Measure ((F.parabolicRescale c t₀).Slice t')).support = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv c t₀ t').surjective y
  have hx : x ∈ (μ.probability (parabolicPreTime t') :
      Measure (F.Slice (parabolicPreTime t'))).support := by
    rw [hμ]
    exact mem_univ x
  rw [ConjugateHeatFlow.parabolicRescale_probability, ProbabilityMeasure.toMeasure_map]
  have hcont : Continuous (F.parabolicRescaleEquiv c t₀ t') := ScaledMetric.continuous_mk
  exact Measure.mem_support_map_of_continuous _ hcont hx

end Flow

end Bamler.MetricFlow

namespace Bamler.MetricFlowPair

open MetricFlow

variable {I J : Set ℝ}

section Rescale

variable (P : MetricFlowPair.{u} I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)

/-- Parabolic rescaling of a metric flow pair by `c` with time shift `t₀`: the times are
`c² t + t₀` for the original times `t`, distances are multiplied by `c`, and the distinguished
conjugate heat flow is transported slice by slice. -/
def parabolicRescale : MetricFlowPair.{u} (parabolicTimes I c t₀) where
  times := parabolicTimes P.times c t₀
  subset := parabolicTimes_mono P.subset
  null_compl := volume_parabolicTimes_eq_zero P.null_compl
  flow := P.flow.parabolicRescale c t₀
  conjugate := P.conjugate.parabolicRescale P.flow c t₀
  fullSupport := P.conjugate.support_parabolicRescale P.flow c t₀ P.fullSupport

/-- The actual times of the rescaled pair are the rescaled actual times. -/
@[simp] theorem parabolicRescale_times :
    (P.parabolicRescale c t₀).times = parabolicTimes P.times c t₀ := rfl

/-- The flow of the rescaled pair is the rescaled flow. -/
@[simp] theorem parabolicRescale_flow :
    (P.parabolicRescale c t₀).flow = P.flow.parabolicRescale c t₀ := rfl

/-- The distinguished flow of the rescaled pair is the transported distinguished flow. -/
@[simp] theorem parabolicRescale_conjugate :
    (P.parabolicRescale c t₀).conjugate = P.conjugate.parabolicRescale P.flow c t₀ := rfl

/-- The distinguished probability of the rescaled pair at a rescaled time is the original
distinguished probability at the preimage time, transported to the rescaled slice. -/
theorem parabolicRescale_probability (t' : parabolicTimes P.times c t₀) :
    (P.parabolicRescale c t₀).conjugate.probability t' =
      (P.conjugate.probability (parabolicPreTime t')).map
        (P.flow.parabolicRescaleEquiv c t₀ t') := rfl

/-- Journal convention `μ^{-T,λ}_{λ²(t-T)} := μ_t`: the rescaled distinguished probability at
the rescaled time of `t` is `μ_t` transported by the slice identification. -/
theorem parabolicRescale_probability_postTime (t : P.times) :
    (P.parabolicRescale c t₀).conjugate.probability (parabolicPostTime t) =
      (P.conjugate.probability t).map (P.flow.parabolicPostEquiv c t₀ t) :=
  Subtype.ext (P.conjugate.parabolicRescale_probability_postTime P.flow c t₀ t)

/-- Full definition of the rescaled pair on a rescaled set is full definition of the original
pair on the original set. -/
theorem parabolicRescale_isFullyDefinedOn_iff :
    (P.parabolicRescale c t₀).IsFullyDefinedOn (parabolicTimes J c t₀) ↔
      P.IsFullyDefinedOn J := by
  unfold IsFullyDefinedOn
  rw [parabolicRescale_times, parabolicTimes_eq_image, parabolicTimes_eq_image]
  exact image_subset_image_iff (fun a b h => by
    have hc : (c : ℝ) ^ 2 ≠ 0 := (sq_scale_pos (c := c)).ne'
    simpa [hc] using h)

/-- The rescaled pair has a singleton slice at `c² t + t₀` exactly when the original pair has
a singleton slice at `t`; in particular rescaling preserves the classes `F^*`. -/
theorem hasSingletonSlice_parabolicRescale_iff (t : ℝ) :
    (P.parabolicRescale c t₀).HasSingletonSlice ((c : ℝ) ^ 2 * t + t₀) ↔
      P.HasSingletonSlice t := by
  constructor
  · rintro ⟨ht', hsub⟩
    have ht : t ∈ P.times := add_mem_parabolicTimes_iff.mp ht'
    refine ⟨ht, ⟨fun x y => (P.flow.parabolicPostEquiv c t₀ ⟨t, ht⟩).injective ?_⟩⟩
    exact @Subsingleton.elim _ hsub _ _
  · rintro ⟨ht, hsub⟩
    refine ⟨add_mem_parabolicTimes_iff.mpr ht, ⟨fun x y => ?_⟩⟩
    obtain ⟨x, rfl⟩ := (P.flow.parabolicPostEquiv c t₀ ⟨t, ht⟩).surjective x
    obtain ⟨y, rfl⟩ := (P.flow.parabolicPostEquiv c t₀ ⟨t, ht⟩).surjective y
    rw [@Subsingleton.elim _ hsub x y]

end Rescale

/-- The journal pair `(X^{-T,λ}, (μ^{-T,λ}_{λ²(t-T)} := μ_t))` with `λ = c`: the time shift by
`-T` followed by parabolic rescaling by `c`. -/
abbrev shiftRescale (P : MetricFlowPair.{u} I) (T : ℝ) (c : ℝ≥0) [NeZero c] :
    MetricFlowPair.{u} (parabolicTimes I c (-((c : ℝ) ^ 2 * T))) :=
  P.parabolicRescale c (-((c : ℝ) ^ 2 * T))

section Restrict

variable (P : MetricFlowPair.{u} I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)

/-- Rescaling commutes with restriction to a smaller ambient time set, definitionally: the
rescaled restriction to `J` is the restriction of the rescaled pair to the rescaled `J`. -/
theorem parabolicRescale_restrict (hJI : J ⊆ I) :
    (P.restrict hJI).parabolicRescale c t₀ =
      (P.parabolicRescale c t₀).restrict (parabolicTimes_mono hJI) := rfl

/-- The journal operation commutes with restriction to a smaller ambient time set. -/
theorem shiftRescale_restrict (hJI : J ⊆ I) (T : ℝ) :
    (P.restrict hJI).shiftRescale T c = (P.shiftRescale T c).restrict (parabolicTimes_mono hJI) :=
  rfl

end Restrict

end Bamler.MetricFlowPair

end
