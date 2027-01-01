/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.Topology.MetricSpace.ScaledMetric
import RicciFlow.MeasureTheory.MetricVariance.Dilation

/-!
# Parabolic rescaling and time shifts of metric flows

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 3.4
and the scaling clause of Remark 3.22 (arXiv 2008.09298v2: the lemma after
`Lem_met_flow_T_positive` and the remark after `Def_H_Concentration`).

For a factor `c ≠ 0` and a shift `t₀`, the rescaled flow lives over the times `t'` with
`(t' - t₀) / c² ∈ I`. Its slice at `t'` is the original slice at `(t' - t₀) / c²` with every
distance multiplied by `c`, and its conjugate heat kernels are the original kernels transported
by the canonical slice maps. The Gaussian regularization law and the reproduction formula are
proved for the new flow, not assumed.

The printed formula of the source lemma omits the factor `c` on distances. Without it the
Gaussian law is not invariant for `c > 1`, because the Lipschitz constant `(t - s + T)^{-1/2}`
would have to improve to `(c²(t - s) + T)^{-1/2}`. This file uses the standard parabolic
scaling `d' = c d`, `t' = c² t + t₀`. With it, H-concentration (3.8) is invariant with the
same constant `H`, as Remark 3.22 asserts.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ}

section Time

/-- The times of a rescaled flow: those whose parabolic preimage `(t' - t₀) / c²` lies in `I`. -/
def parabolicTimes (I : Set ℝ) (c : ℝ≥0) (t₀ : ℝ) : Set ℝ :=
  (fun t' : ℝ => (t' - t₀) / (c : ℝ) ^ 2) ⁻¹' I

/-- The original time of a rescaled time. -/
def parabolicPreTime {c : ℝ≥0} {t₀ : ℝ} (t' : parabolicTimes I c t₀) : I :=
  ⟨((t' : ℝ) - t₀) / (c : ℝ) ^ 2, t'.2⟩

@[simp] theorem coe_parabolicPreTime {c : ℝ≥0} {t₀ : ℝ} (t' : parabolicTimes I c t₀) :
    (parabolicPreTime t' : ℝ) = ((t' : ℝ) - t₀) / (c : ℝ) ^ 2 := rfl

variable {c : ℝ≥0} [NeZero c] {t₀ : ℝ}

theorem sq_scale_pos : 0 < (c : ℝ) ^ 2 :=
  pow_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne c))) 2

/-- The rescaled time `c² t + t₀` of an original time. -/
def parabolicPostTime (t : I) : parabolicTimes I c t₀ :=
  ⟨(c : ℝ) ^ 2 * t + t₀, by
    change ((c : ℝ) ^ 2 * t + t₀ - t₀) / (c : ℝ) ^ 2 ∈ I
    rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne']
    exact t.2⟩

@[simp] theorem coe_parabolicPostTime (t : I) :
    (parabolicPostTime (c := c) (t₀ := t₀) t : ℝ) = (c : ℝ) ^ 2 * t + t₀ := rfl

@[simp] theorem parabolicPreTime_postTime (t : I) :
    parabolicPreTime (parabolicPostTime (c := c) (t₀ := t₀) t) = t := by
  apply Subtype.ext
  simp [mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne']

@[simp] theorem parabolicPostTime_preTime (t' : parabolicTimes I c t₀) :
    parabolicPostTime (parabolicPreTime t') = t' := by
  apply Subtype.ext
  simp [mul_div_cancel₀ _ (sq_scale_pos (c := c)).ne']

theorem parabolicPreTime_le_iff {s' t' : parabolicTimes I c t₀} :
    parabolicPreTime s' ≤ parabolicPreTime t' ↔ s' ≤ t' := by
  change ((s' : ℝ) - t₀) / (c : ℝ) ^ 2 ≤ ((t' : ℝ) - t₀) / (c : ℝ) ^ 2 ↔ (s' : ℝ) ≤ t'
  rw [div_le_div_iff_of_pos_right sq_scale_pos, sub_le_sub_iff_right]

theorem parabolicPreTime_lt_iff {s' t' : parabolicTimes I c t₀} :
    parabolicPreTime s' < parabolicPreTime t' ↔ s' < t' := by
  change ((s' : ℝ) - t₀) / (c : ℝ) ^ 2 < ((t' : ℝ) - t₀) / (c : ℝ) ^ 2 ↔ (s' : ℝ) < t'
  rw [div_lt_div_iff_of_pos_right sq_scale_pos, sub_lt_sub_iff_right]

/-- Rescaled elapsed time is `c²` times the original elapsed time. -/
theorem sub_parabolicTimes (s' t' : parabolicTimes I c t₀) :
    (t' : ℝ) - s' = (c : ℝ) ^ 2 * ((parabolicPreTime t' : ℝ) - parabolicPreTime s') := by
  rw [coe_parabolicPreTime, coe_parabolicPreTime, ← sub_div,
    mul_div_cancel₀ _ (sq_scale_pos (c := c)).ne']
  ring

/-- The parabolic time correspondence `t ↦ c² t + t₀` as an order isomorphism. -/
def parabolicTimeOrderIso (I : Set ℝ) (c : ℝ≥0) [NeZero c] (t₀ : ℝ) :
    I ≃o parabolicTimes I c t₀ where
  toFun := parabolicPostTime
  invFun := parabolicPreTime
  left_inv := parabolicPreTime_postTime
  right_inv := parabolicPostTime_preTime
  map_rel_iff' {s t} := by
    change parabolicPostTime s ≤ parabolicPostTime t ↔ s ≤ t
    rw [← parabolicPreTime_le_iff, parabolicPreTime_postTime, parabolicPreTime_postTime]

@[simp] theorem parabolicTimeOrderIso_apply (t : I) :
    parabolicTimeOrderIso I c t₀ t = parabolicPostTime t := rfl

@[simp] theorem parabolicTimeOrderIso_symm_apply (t' : parabolicTimes I c t₀) :
    (parabolicTimeOrderIso I c t₀).symm t' = parabolicPreTime t' := rfl

end Time

/-- Transport a kernel to rescaled copies of its source and target. -/
private noncomputable def scaledKernel {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] (c : ℝ≥0) [NeZero c]
    (κ : Kernel X Y) : Kernel (ScaledMetric c X) (ScaledMetric c Y) :=
  (κ.map ScaledMetric.mk).comap ScaledMetric.val ScaledMetric.measurable_val

private theorem scaledKernel_apply {X Y : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] (c : ℝ≥0) [NeZero c]
    (κ : Kernel X Y) (x : ScaledMetric c X) :
    scaledKernel c κ x = (κ x.val).map ScaledMetric.mk := by
  rw [scaledKernel, Kernel.comap_apply, Kernel.map_apply _ ScaledMetric.measurable_mk]

/-- Parabolic rescaling by `c ≠ 0` and time shift by `t₀` of a metric flow, journal Lemma 3.4
with distances scaled by `c`. -/
noncomputable def parabolicRescale (F : MetricFlow.{u} I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ) :
    MetricFlow.{u} (parabolicTimes I c t₀) where
  Slice t' := ScaledMetric c (F.Slice (parabolicPreTime t'))
  metric _ := inferInstance
  complete _ := inferInstance
  separable _ := inferInstance
  measurableSpace _ := inferInstance
  borelSpace _ := inferInstance
  kernel s' t' h := scaledKernel c (F.kernel _ _ (parabolicPreTime_le_iff.mpr h))
  markov s' t' h := by
    unfold scaledKernel
    have := Kernel.IsMarkovKernel.map (F.kernel _ _ (parabolicPreTime_le_iff.mpr h))
      (ScaledMetric.measurable_mk (c := c))
    exact Kernel.IsMarkovKernel.comap _ ScaledMetric.measurable_val
  kernel_refl t' := by
    ext1 x
    rw [scaledKernel_apply, F.kernel_refl, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' ScaledMetric.measurable_mk, ScaledMetric.mk_val]
  kernel_comp r' s' t' hrs hst := by
    ext x A hA
    rw [Kernel.comp_apply' _ _ _ hA, scaledKernel_apply, scaledKernel_apply,
      Measure.map_apply ScaledMetric.measurable_mk hA, ← F.kernel_comp _ _ _
        (parabolicPreTime_le_iff.mpr hrs) (parabolicPreTime_le_iff.mpr hst),
      Kernel.comp_apply' _ _ _ (ScaledMetric.measurable_mk hA),
      lintegral_map (Kernel.measurable_coe _ hA) ScaledMetric.measurable_mk]
    congr 1
    funext y
    rw [scaledKernel_apply, Measure.map_apply ScaledMetric.measurable_mk hA]
  gaussian_regularization s' t' hst T' u' hu' hb' hinit' := by
    have hc2 : ((c : ℝ≥0) ^ 2) ≠ 0 := pow_ne_zero 2 (NeZero.ne c)
    set T : ℝ≥0 := T' / c ^ 2 with hTdef
    have hTT' : c ^ 2 * T = T' := mul_div_cancel₀ T' hc2
    have hst0 : parabolicPreTime s' < parabolicPreTime t' := parabolicPreTime_lt_iff.mpr hst
    have hu : Measurable (fun y => u' (ScaledMetric.mk y)) :=
      hu'.comp ScaledMetric.measurable_mk
    have hinit : 0 < T → ∃ f : F.Slice (parabolicPreTime s') → ℝ,
        LipschitzWith (NNReal.sqrt T)⁻¹ f ∧
          ∀ y, u' (ScaledMetric.mk y) = gaussianProfile (f y) := by
      intro hT
      have hT' : 0 < T' := by
        rcases eq_or_ne T' 0 with h0 | h0
        · rw [hTdef, h0, zero_div] at hT
          exact absurd hT (lt_irrefl 0)
        · exact pos_iff_ne_zero.mpr h0
      obtain ⟨f', hf', heq'⟩ := hinit' hT'
      refine ⟨fun y => f' (ScaledMetric.mk y), ?_, fun y => heq' _⟩
      have hK : (NNReal.sqrt T)⁻¹ = (NNReal.sqrt T')⁻¹ * c := by
        rw [hTdef, NNReal.sqrt_div, NNReal.sqrt_sq, inv_div, div_eq_mul_inv, mul_comm]
      rw [hK]
      exact hf'.comp ScaledMetric.lipschitzWith_mk
    rcases F.gaussian_regularization _ _ hst0 T _ hu (fun y => hb' _) hinit with
      ⟨k, hk⟩ | ⟨f, hf, heq⟩
    · left
      refine ⟨k, fun x => ?_⟩
      change ∫ y, u' y ∂scaledKernel c (F.kernel _ _ _) x = k
      rw [scaledKernel_apply, integral_map ScaledMetric.measurable_mk.aemeasurable
        hu'.aestronglyMeasurable]
      exact hk x.val
    · right
      refine ⟨fun x => f x.val, ?_, fun x => ?_⟩
      · have hsub : Real.toNNReal ((t' : ℝ) - s') =
            c ^ 2 * Real.toNNReal ((parabolicPreTime t' : ℝ) - parabolicPreTime s') := by
          rw [sub_parabolicTimes, Real.toNNReal_mul (sq_nonneg _), ← NNReal.coe_pow,
            Real.toNNReal_coe]
        have hK : (NNReal.sqrt (Real.toNNReal ((t' : ℝ) - s') + T'))⁻¹ =
            (NNReal.sqrt (Real.toNNReal ((parabolicPreTime t' : ℝ) - parabolicPreTime s') + T))⁻¹ *
              c⁻¹ := by
          rw [hsub, ← hTT', ← mul_add, NNReal.sqrt_mul, NNReal.sqrt_sq, mul_inv, mul_comm]
        rw [hK]
        exact hf.comp ScaledMetric.lipschitzWith_val
      · change ∫ y, u' y ∂scaledKernel c (F.kernel _ _ _) x = gaussianProfile (f x.val)
        rw [scaledKernel_apply, integral_map ScaledMetric.measurable_mk.aemeasurable
          hu'.aestronglyMeasurable]
        exact heq x.val

variable (F : MetricFlow.{u} I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)

/-- The canonical identification of an original slice with the corresponding rescaled slice. -/
noncomputable def parabolicRescaleEquiv (t' : parabolicTimes I c t₀) :
    F.Slice (parabolicPreTime t') ≃ᵐ (F.parabolicRescale c t₀).Slice t' :=
  ScaledMetric.measurableEquiv c _

/-- The canonical slice identification multiplies distances by `c`. -/
@[simp] theorem edist_parabolicRescaleEquiv (t' : parabolicTimes I c t₀)
    (x y : F.Slice (parabolicPreTime t')) :
    edist (F.parabolicRescaleEquiv c t₀ t' x) (F.parabolicRescaleEquiv c t₀ t' y) =
      c * edist x y := rfl

/-- The canonical slice identification multiplies distances by `c`. -/
@[simp] theorem dist_parabolicRescaleEquiv (t' : parabolicTimes I c t₀)
    (x y : F.Slice (parabolicPreTime t')) :
    dist (F.parabolicRescaleEquiv c t₀ t' x) (F.parabolicRescaleEquiv c t₀ t' y) =
      c * dist x y := rfl

/-- The rescaled conjugate heat kernels are the original kernels transported by the canonical
slice identifications: the producer equation of journal Lemma 3.4. -/
theorem parabolicRescale_kernel_apply {s' t' : parabolicTimes I c t₀} (h : s' ≤ t')
    (x : F.Slice (parabolicPreTime t')) :
    (F.parabolicRescale c t₀).kernel s' t' h (F.parabolicRescaleEquiv c t₀ t' x) =
      (F.kernel _ _ (parabolicPreTime_le_iff.mpr h) x).map (F.parabolicRescaleEquiv c t₀ s') :=
  scaledKernel_apply c _ _

/-- Pulling a rescaled kernel back to the original slice recovers the original kernel. -/
theorem map_symm_parabolicRescale_kernel {s' t' : parabolicTimes I c t₀} (h : s' ≤ t')
    (x : (F.parabolicRescale c t₀).Slice t') :
    ((F.parabolicRescale c t₀).kernel s' t' h x).map (F.parabolicRescaleEquiv c t₀ s').symm =
      F.kernel _ _ (parabolicPreTime_le_iff.mpr h) ((F.parabolicRescaleEquiv c t₀ t').symm x) := by
  obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv c t₀ t').surjective x
  rw [parabolicRescale_kernel_apply, Measure.map_map (MeasurableEquiv.measurable _)
    (MeasurableEquiv.measurable _)]
  simp

/-- Conjugate heat flows of the original flow, transported to the rescaled flow. -/
noncomputable def ConjugateHeatFlow.parabolicRescale (μ : F.ConjugateHeatFlow) :
    (F.parabolicRescale c t₀).ConjugateHeatFlow where
  probability t' := (μ.probability (parabolicPreTime t')).map (F.parabolicRescaleEquiv c t₀ t')
  reproduction s' t' h := by
    ext A hA
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (MeasurableEquiv.measurable _) hA,
      μ.reproduction _ _ (parabolicPreTime_le_iff.mpr h),
      Measure.bind_apply ((MeasurableEquiv.measurable _) hA)
        (Kernel.aemeasurable _), ProbabilityMeasure.toMeasure_map,
      Measure.bind_apply hA (Kernel.aemeasurable _),
      lintegral_map (Kernel.measurable_coe _ hA) (MeasurableEquiv.measurable _)]
    congr 1
    funext x
    rw [parabolicRescale_kernel_apply, Measure.map_apply (MeasurableEquiv.measurable _) hA]

@[simp] theorem ConjugateHeatFlow.parabolicRescale_probability (μ : F.ConjugateHeatFlow)
    (t' : parabolicTimes I c t₀) :
    (μ.parabolicRescale F c t₀).probability t' =
      (μ.probability (parabolicPreTime t')).map (F.parabolicRescaleEquiv c t₀ t') := rfl

section Concentration

private theorem metricVariance_parabolicRescale_kernel {s' t' : parabolicTimes I c t₀}
    (h : s' ≤ t') (x y : F.Slice (parabolicPreTime t')) :
    metricVariance ((F.parabolicRescale c t₀).kernel s' t' h (F.parabolicRescaleEquiv c t₀ t' x))
      ((F.parabolicRescale c t₀).kernel s' t' h (F.parabolicRescaleEquiv c t₀ t' y)) =
      (c : ℝ≥0∞) ^ 2 * metricVariance (F.kernel _ _ (parabolicPreTime_le_iff.mpr h) x)
        (F.kernel _ _ (parabolicPreTime_le_iff.mpr h) y) := by
  rw [parabolicRescale_kernel_apply, parabolicRescale_kernel_apply]
  exact metricVariance_map_of_edist_eq _ _ (MeasurableEquiv.measurable _)
    (edist_parabolicRescaleEquiv F c t₀ s')

private theorem ofReal_mul_sub_parabolicTimes (H : ℝ≥0) (s' t' : parabolicTimes I c t₀) :
    ENNReal.ofReal ((H : ℝ) * ((t' : ℝ) - s')) =
      (c : ℝ≥0∞) ^ 2 * ENNReal.ofReal ((H : ℝ) *
        ((parabolicPreTime t' : ℝ) - parabolicPreTime s')) := by
  rw [sub_parabolicTimes, mul_left_comm, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow
    c.coe_nonneg, ENNReal.ofReal_coe_nnreal]

private theorem sq_scale_ne_zero : (c : ℝ≥0∞) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr (NeZero.ne c))

omit [NeZero c] in
private theorem sq_scale_ne_top : (c : ℝ≥0∞) ^ 2 ≠ ∞ :=
  ENNReal.pow_ne_top ENNReal.coe_ne_top

/-- H-concentration is invariant under parabolic rescaling and time shift with the same `H`:
the scaling clause of journal Remark 3.22. -/
theorem isHConcentrated_parabolicRescale_iff (H : ℝ≥0) :
    (F.parabolicRescale c t₀).IsHConcentrated H ↔ F.IsHConcentrated H := by
  constructor
  · intro hR s t hst x y
    obtain ⟨t', rfl⟩ : ∃ t', parabolicPreTime (c := c) (t₀ := t₀) t' = t :=
      ⟨parabolicPostTime t, parabolicPreTime_postTime t⟩
    obtain ⟨s', rfl⟩ : ∃ s', parabolicPreTime (c := c) (t₀ := t₀) s' = s :=
      ⟨parabolicPostTime s, parabolicPreTime_postTime s⟩
    have h := hR s' t' (parabolicPreTime_le_iff.mp hst) (F.parabolicRescaleEquiv c t₀ t' x)
      (F.parabolicRescaleEquiv c t₀ t' y)
    rw [metricVariance_parabolicRescale_kernel, edist_parabolicRescaleEquiv,
      ofReal_mul_sub_parabolicTimes, mul_pow, ← mul_add] at h
    exact (ENNReal.mul_le_mul_iff_right (sq_scale_ne_zero c) (sq_scale_ne_top c)).mp h
  · intro hF s' t' h x y
    obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv c t₀ t').surjective x
    obtain ⟨y, rfl⟩ := (F.parabolicRescaleEquiv c t₀ t').surjective y
    rw [metricVariance_parabolicRescale_kernel, edist_parabolicRescaleEquiv,
      ofReal_mul_sub_parabolicTimes, mul_pow, ← mul_add]
    exact mul_le_mul_right (hF _ _ (parabolicPreTime_le_iff.mpr h) x y) _

/-- H-centers correspond under parabolic rescaling with the same `H`. -/
theorem isHCenter_parabolicRescale_iff (H : ℝ≥0) {s' t' : parabolicTimes I c t₀} (h : s' ≤ t')
    (x : F.Slice (parabolicPreTime t')) (z : F.Slice (parabolicPreTime s')) :
    (F.parabolicRescale c t₀).IsHCenter H s' t' h (F.parabolicRescaleEquiv c t₀ t' x)
        (F.parabolicRescaleEquiv c t₀ s' z) ↔
      F.IsHCenter H _ _ (parabolicPreTime_le_iff.mpr h) x z := by
  unfold IsHCenter
  rw [parabolicRescale_kernel_apply, ← Measure.map_dirac' (MeasurableEquiv.measurable _),
    metricVariance_map_of_edist_eq _ _ (MeasurableEquiv.measurable _)
      (edist_parabolicRescaleEquiv F c t₀ s'), ofReal_mul_sub_parabolicTimes]
  exact ENNReal.mul_le_mul_iff_right (sq_scale_ne_zero c) (sq_scale_ne_top c)

end Concentration

section Laws

/-- At scale one with no shift the time set is unchanged. -/
@[simp] theorem parabolicTimes_one_zero (I : Set ℝ) : parabolicTimes I 1 0 = I := by
  ext t
  simp [parabolicTimes]

/-- At scale one with no shift each time corresponds to itself. -/
theorem coe_parabolicPreTime_one_zero (t' : parabolicTimes I 1 0) :
    (parabolicPreTime t' : ℝ) = t' := by
  simp

/-- At scale one the canonical slice identification is an isometry. -/
theorem isometry_parabolicRescaleEquiv_one (t₀ : ℝ) (t' : parabolicTimes I 1 t₀) :
    Isometry (F.parabolicRescaleEquiv 1 t₀ t') := fun x y => by
  simp

/-- Rescaling twice gives the times of one rescaling by the product of the factors. -/
theorem parabolicTimes_parabolicTimes (I : Set ℝ) (c₁ c₂ : ℝ≥0) [NeZero c₁] [NeZero c₂]
    (t₁ t₂ : ℝ) :
    parabolicTimes (parabolicTimes I c₁ t₁) c₂ t₂ =
      parabolicTimes I (c₂ * c₁) ((c₂ : ℝ) ^ 2 * t₁ + t₂) := by
  ext t
  have h1 : (c₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c₁)
  have h2 : (c₂ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c₂)
  simp only [parabolicTimes, mem_preimage, NNReal.coe_mul]
  rw [show ((t - t₂) / (c₂ : ℝ) ^ 2 - t₁) / (c₁ : ℝ) ^ 2 =
      (t - ((c₂ : ℝ) ^ 2 * t₁ + t₂)) / ((c₂ : ℝ) * c₁) ^ 2 by field_simp; ring]

/-- The original time of a twice-rescaled time is its preimage under the composite map. -/
theorem coe_parabolicPreTime_parabolicPreTime {c₁ c₂ : ℝ≥0} [NeZero c₁] [NeZero c₂]
    {t₁ t₂ : ℝ} (t' : parabolicTimes (parabolicTimes I c₁ t₁) c₂ t₂) :
    (parabolicPreTime (parabolicPreTime t') : ℝ) =
      ((t' : ℝ) - ((c₂ : ℝ) ^ 2 * t₁ + t₂)) / ((c₂ : ℝ) * c₁) ^ 2 := by
  have h1 : (c₁ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c₁)
  have h2 : (c₂ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne c₂)
  simp only [coe_parabolicPreTime]
  field_simp
  ring

/-- The composite canonical slice identification multiplies distances by the product of the
factors. -/
theorem edist_parabolicRescaleEquiv_comp {c₁ c₂ : ℝ≥0} [NeZero c₁] [NeZero c₂] {t₁ t₂ : ℝ}
    (t' : parabolicTimes (parabolicTimes I c₁ t₁) c₂ t₂)
    (x y : F.Slice (parabolicPreTime (parabolicPreTime t'))) :
    edist ((F.parabolicRescale c₁ t₁).parabolicRescaleEquiv c₂ t₂ t'
        (F.parabolicRescaleEquiv c₁ t₁ _ x))
      ((F.parabolicRescale c₁ t₁).parabolicRescaleEquiv c₂ t₂ t'
        (F.parabolicRescaleEquiv c₁ t₁ _ y)) = (c₂ * c₁ : ℝ≥0) * edist x y := by
  simp [mul_assoc]

/-- The kernels of a twice-rescaled flow are the original kernels transported by the composite
canonical slice identification. -/
theorem parabolicRescale_parabolicRescale_kernel_apply {c₁ c₂ : ℝ≥0} [NeZero c₁] [NeZero c₂]
    {t₁ t₂ : ℝ} {s' t' : parabolicTimes (parabolicTimes I c₁ t₁) c₂ t₂} (h : s' ≤ t')
    (x : F.Slice (parabolicPreTime (parabolicPreTime t'))) :
    ((F.parabolicRescale c₁ t₁).parabolicRescale c₂ t₂).kernel s' t' h
        ((F.parabolicRescale c₁ t₁).parabolicRescaleEquiv c₂ t₂ t'
          (F.parabolicRescaleEquiv c₁ t₁ _ x)) =
      (F.kernel _ _ (parabolicPreTime_le_iff.mpr (parabolicPreTime_le_iff.mpr h)) x).map
        ((F.parabolicRescale c₁ t₁).parabolicRescaleEquiv c₂ t₂ s' ∘
          F.parabolicRescaleEquiv c₁ t₁ _) := by
  rw [parabolicRescale_kernel_apply, parabolicRescale_kernel_apply,
    Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]

end Laws

end Bamler.MetricFlow

end
