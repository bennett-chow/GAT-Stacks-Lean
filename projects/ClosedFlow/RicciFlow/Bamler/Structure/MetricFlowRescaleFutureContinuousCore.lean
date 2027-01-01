/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.FlowIsometryRescaling
import RicciFlow.Bamler.MetricFlow.TimeContinuityResidualSemicontinuity

/-! # Parabolic rescaling keeps future continuity

Bamler II (arXiv:2008.09298v2), Definition 4.7 and Lemma 3.4 / Remark 3.22.

A conjugate heat flow `μ'` of the rescaled flow `F^{c, t₀}` on a time set `J'` is pulled back
to a conjugate heat flow `μ` of `F` on the parabolic preimage `J = {s | c² s + t₀ ∈ J'}`: its
slice at `s` is the pushforward of `μ'_{c² s + t₀}` by the inverse slice identification
(which multiplies distances by `c⁻¹`). Variances scale by `c⁻²` and mean distances by `c⁻¹`;
the time map `u ↦ (u - t₀) / c²` is continuous and monotone, so right continuity of the mean
distance of `μ` at the original time gives that of `μ'` at the rescaled time.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

noncomputable section

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- A pushforward by a map multiplying distances by `c` multiplies the independent mean
distance by `c`, including infinite values. -/
theorem metricMeanDistance_map_of_edist_eq' {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ ν : Measure X) [SFinite ν] {f : X → Y} (hf : Measurable f) {c : ℝ≥0}
    (hc : ∀ x y, edist (f x) (f y) = c * edist x y) :
    metricMeanDistance (μ.map f) (ν.map f) = (c : ℝ≥0∞) * metricMeanDistance μ ν := by
  rw [metricMeanDistance_map μ ν f hf]
  unfold metricMeanDistance
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  congr 1
  funext x
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  simp only [hc]

variable (F : MetricFlow.{u} I) (c : ℝ≥0) [NeZero c] (t₀ : ℝ)

private theorem parabolic_pre_post_val (s : ℝ) :
    (((c : ℝ) ^ 2 * s + t₀) - t₀) / (c : ℝ) ^ 2 = s := by
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (sq_scale_pos (c := c)).ne']

/-- **Parabolic rescaling keeps future continuity at a time.** If `F` is future continuous at
the original time `(t' - t₀) / c²`, then `F^{c, t₀}` is future continuous at `t'`. -/
theorem isFutureContinuousAt_parabolicRescale (t' : parabolicTimes I c t₀)
    (hF : F.IsFutureContinuousAt (parabolicPreTime t')) :
    (F.parabolicRescale c t₀).IsFutureContinuousAt t' := by
  rw [isFutureContinuousAt_iff_forall_continuousWithinAt] at hF ⊢
  intro J' hJ' h₀' μ' hfin'
  let p : ℝ → ℝ := fun s => (c : ℝ) ^ 2 * s + t₀
  let J : Set ℝ := p ⁻¹' J'
  have hJ : J ⊆ I := fun s hs => by
    have h := hJ' hs
    change (p s - t₀) / (c : ℝ) ^ 2 ∈ I at h
    rwa [parabolic_pre_post_val] at h
  let q : J → J' := fun s => ⟨p s, s.2⟩
  have hq : ∀ s : J, parabolicPreTime (⟨p s, hJ' s.2⟩ : parabolicTimes I c t₀) =
      ⟨s, hJ s.2⟩ := fun s => Subtype.ext (parabolic_pre_post_val c t₀ s)
  have hqmono : ∀ s t : J, s ≤ t →
      (⟨p s, hJ' s.2⟩ : parabolicTimes I c t₀) ≤ ⟨p t, hJ' t.2⟩ := fun s t hst => by
    have h : (s : ℝ) ≤ t := hst
    change (c : ℝ) ^ 2 * s + t₀ ≤ (c : ℝ) ^ 2 * t + t₀
    gcongr
  let e : ∀ s : J, ((F.parabolicRescale c t₀).restrict hJ').Slice (q s) → (F.restrict hJ).Slice s :=
    fun s x => F.sliceCongr (hq s)
      ((F.parabolicRescaleEquiv c t₀ ⟨p s, hJ' s.2⟩).symm x)
  have he_meas : ∀ s, Measurable (e s) := fun s =>
    (F.sliceCongr (hq s)).continuous.measurable.comp (MeasurableEquiv.measurable _)
  have he_edist : ∀ s x y, edist (e s x) (e s y) = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro s x y
    obtain ⟨x, rfl⟩ := (F.parabolicRescaleEquiv c t₀ ⟨p s, hJ' s.2⟩).surjective x
    obtain ⟨y, rfl⟩ := (F.parabolicRescaleEquiv c t₀ ⟨p s, hJ' s.2⟩).surjective y
    change edist (F.sliceCongr (hq s) ((F.parabolicRescaleEquiv c t₀ _).symm
        (F.parabolicRescaleEquiv c t₀ _ x)))
      (F.sliceCongr (hq s) ((F.parabolicRescaleEquiv c t₀ _).symm
        (F.parabolicRescaleEquiv c t₀ _ y))) =
      ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * edist (F.parabolicRescaleEquiv c t₀ ⟨p s, hJ' s.2⟩ x)
        (F.parabolicRescaleEquiv c t₀ ⟨p s, hJ' s.2⟩ y)
    rw [MeasurableEquiv.symm_apply_apply, MeasurableEquiv.symm_apply_apply,
      IsometryEquiv.edist_eq, edist_parabolicRescaleEquiv, ← mul_assoc,
      ENNReal.coe_inv (NeZero.ne c), ENNReal.inv_mul_cancel ScaledMetric.coe_ne_zero
        ENNReal.coe_ne_top, one_mul]
  have hker : ∀ (s t : J) (hst : s ≤ t) (x : ((F.parabolicRescale c t₀).restrict hJ').Slice (q t)),
      (((F.parabolicRescale c t₀).restrict hJ').kernel (q s) (q t) (hqmono s t hst) x).map (e s) =
        (F.restrict hJ).kernel s t hst (e t x) := by
    intro s t hst x
    have h1 := map_symm_parabolicRescale_kernel F c t₀ (hqmono s t hst) x
    have h2 := map_sliceCongr_kernel F (hq s) (hq t)
      (parabolicPreTime_le_iff.mpr (hqmono s t hst)) hst
      ((F.parabolicRescaleEquiv c t₀ _).symm x)
    refine Eq.trans ?_ h2
    rw [← h1, Measure.map_map (F.sliceCongr (hq s)).continuous.measurable
      (MeasurableEquiv.measurable _)]
    rfl
  let μ : (F.restrict hJ).ConjugateHeatFlow :=
    { probability := fun s => (μ'.probability (q s)).map (e s)
      reproduction := fun s t hst => by
        ext A hA
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
          Measure.map_apply (he_meas s) hA, μ'.reproduction (q s) (q t) (hqmono s t hst),
          Measure.bind_apply (he_meas s hA) (Kernel.aemeasurable _),
          Measure.bind_apply hA (Kernel.aemeasurable _),
          lintegral_map (Kernel.measurable_coe _ hA) (he_meas t)]
        congr 1
        funext x
        rw [← hker s t hst x, Measure.map_apply (he_meas s) hA] }
  have hvar : ∀ s, metricVariance (μ.probability s : Measure ((F.restrict hJ).Slice s))
      (μ.probability s) = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) ^ 2 *
        metricVariance (μ'.probability (q s) :
          Measure (((F.parabolicRescale c t₀).restrict hJ').Slice (q s)))
          (μ'.probability (q s)) := fun s => by
    change metricVariance (((μ'.probability (q s)).map (e s) :
      ProbabilityMeasure _) : Measure ((F.restrict hJ).Slice s)) _ = _
    rw [ProbabilityMeasure.toMeasure_map]
    exact metricVariance_map_of_edist_eq _ _ (he_meas s) (he_edist s)
  have hmean : ∀ s, metricMeanDistance (μ.probability s : Measure ((F.restrict hJ).Slice s))
      (μ.probability s) = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) *
        metricMeanDistance (μ'.probability (q s) :
          Measure (((F.parabolicRescale c t₀).restrict hJ').Slice (q s)))
          (μ'.probability (q s)) := fun s => by
    change metricMeanDistance (((μ'.probability (q s)).map (e s) :
      ProbabilityMeasure _) : Measure ((F.restrict hJ).Slice s)) _ = _
    rw [ProbabilityMeasure.toMeasure_map]
    exact metricMeanDistance_map_of_edist_eq' _ _ (he_meas s) (he_edist s)
  have hfin : ∀ s, metricVariance (μ.probability s : Measure ((F.restrict hJ).Slice s))
      (μ.probability s) ≠ ∞ := fun s => by
    rw [hvar]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) (hfin' (q s))
  have hpt : p ((parabolicPreTime t' : I) : ℝ) = t' := by
    simp only [p, coe_parabolicPreTime]
    rw [mul_div_cancel₀ _ (sq_scale_pos (c := c)).ne', sub_add_cancel]
  have h₀ : ((parabolicPreTime t' : I) : ℝ) ∈ J := by
    change p _ ∈ J'
    rw [hpt]
    exact h₀'
  have hc := hF J hJ h₀ μ hfin
  let g' : J → ℝ := fun s => (metricMeanDistance
    (μ'.probability (q s) : Measure (((F.parabolicRescale c t₀).restrict hJ').Slice (q s)))
    (μ'.probability (q s))).toReal
  have hg : (fun s : J => (metricMeanDistance (μ.probability s :
      Measure ((F.restrict hJ).Slice s)) (μ.probability s)).toReal) =
      fun s => ((c⁻¹ : ℝ≥0) : ℝ) * g' s := by
    funext s
    rw [hmean, ENNReal.toReal_mul, ENNReal.coe_toReal]
  rw [hg] at hc
  have key : g' = fun s => (c : ℝ) * (((c⁻¹ : ℝ≥0) : ℝ) * g' s) := by
    funext s
    rw [← mul_assoc, NNReal.coe_inv, mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr (NeZero.ne c)),
      one_mul]
  have hg' : ContinuousWithinAt g' {s : J | ((parabolicPreTime t' : I) : ℝ) ≤ s} ⟨_, h₀⟩ := by
    rw [key]
    exact continuousWithinAt_const.mul hc
  have hrmem : ∀ u : J', ((u : ℝ) - t₀) / (c : ℝ) ^ 2 ∈ J := fun u => by
    change p _ ∈ J'
    simp only [p]
    rw [mul_div_cancel₀ _ (sq_scale_pos (c := c)).ne', sub_add_cancel]
    exact u.2
  let r : J' → J := fun u => ⟨((u : ℝ) - t₀) / (c : ℝ) ^ 2, hrmem u⟩
  have hr : Continuous r := by fun_prop
  have hqr : ∀ u, q (r u) = u := fun u => Subtype.ext (by
    change (c : ℝ) ^ 2 * (((u : ℝ) - t₀) / (c : ℝ) ^ 2) + t₀ = u
    rw [mul_div_cancel₀ _ (sq_scale_pos (c := c)).ne', sub_add_cancel])
  have hfeq : (fun u : J' => (metricMeanDistance (μ'.probability u :
      Measure (((F.parabolicRescale c t₀).restrict hJ').Slice u)) (μ'.probability u)).toReal) =
      g' ∘ r := by
    funext u
    exact congrArg (fun v : J' => (metricMeanDistance (μ'.probability v :
      Measure (((F.parabolicRescale c t₀).restrict hJ').Slice v)) (μ'.probability v)).toReal)
      (hqr u).symm
  rw [hfeq]
  refine hg'.comp_of_eq hr.continuousWithinAt ?_ (Subtype.ext rfl)
  intro u hu
  change ((t' : ℝ) - t₀) / (c : ℝ) ^ 2 ≤ ((u : ℝ) - t₀) / (c : ℝ) ^ 2
  exact div_le_div_of_nonneg_right (sub_le_sub_right hu _) (sq_nonneg _)

/-- **Parabolic rescaling keeps future continuity.** -/
theorem IsFutureContinuous.parabolicRescale {F : MetricFlow.{u} I}
    (hF : F.IsFutureContinuous) : (F.parabolicRescale c t₀).IsFutureContinuous :=
  fun t' => isFutureContinuousAt_parabolicRescale F c t₀ t' (hF _)

end Bamler.MetricFlow

end
