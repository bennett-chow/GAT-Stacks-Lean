/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.Primal
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.HausdorffDistance
/-! # Portmanteau bounds for primal transport convergence in arbitrary Borel ambients
In an arbitrary pseudometric space with a measurable structure containing the open sets (no
completeness, separability or second countability), convergence of probability measures in the
primal `W₁` distance gives the open-set portmanteau lower bound `α(U) ≤ liminf αᵢ(U)`, and hence
weak convergence along countably generated filters. The proof tests against the Lipschitz
cut-offs `min 1 (k · infEDist(·, Uᶜ))` directly through couplings, so no measurability of the
distance on the product and no duality is needed.
-/
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology
namespace MeasureTheory.ProbabilityMeasure
variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]

/-- A measurable extended-real test that increases by at most `L` times the distance changes
its lower integral by at most `L` times the primal transport distance. -/
theorem lintegral_le_lintegral_add_mul_wassersteinOnePrimal (α β : ProbabilityMeasure Z)
    {g : Z → ℝ≥0∞} (hg : Measurable g) {L : ℝ≥0} (hL : ∀ x y, g y ≤ g x + L * edist x y) :
    ∫⁻ z, g z ∂(β : Measure Z) ≤
      ∫⁻ z, g z ∂(α : Measure Z) + L * wassersteinOnePrimal α β := by
  have key (q : Measure (Z × Z)) (hq : q.IsCoupling (α : Measure Z) (β : Measure Z)) :
      ∫⁻ z, g z ∂(β : Measure Z) ≤
        ∫⁻ z, g z ∂(α : Measure Z) + L * ∫⁻ p, edist p.1 p.2 ∂q := by
    have h₁ : ∫⁻ z, g z ∂(β : Measure Z) = ∫⁻ p, g p.2 ∂q := by
      rw [← hq.snd_eq, Measure.snd, lintegral_map hg measurable_snd]
    have h₂ : ∫⁻ z, g z ∂(α : Measure Z) = ∫⁻ p, g p.1 ∂q := by
      rw [← hq.fst_eq, Measure.fst, lintegral_map hg measurable_fst]
    rw [h₁, h₂, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
      ← lintegral_add_left (f := fun p : Z × Z => g p.1) (hg.comp measurable_fst)]
    exact lintegral_mono fun p => hL p.1 p.2
  by_cases hL0 : L = 0
  · subst hL0
    simpa using key _ (Measure.isCoupling_prod (α : Measure Z) (β : Measure Z))
  have hL0' : (L : ℝ≥0∞) ≠ 0 := by exact_mod_cast hL0
  rw [wassersteinOnePrimal, ENNReal.mul_iInf_of_ne hL0' ENNReal.coe_ne_top, ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  rw [ENNReal.mul_iInf_of_ne hL0' ENNReal.coe_ne_top, ENNReal.add_iInf]
  exact le_iInf fun hq => key q hq

/-- The Lipschitz cut-off of a set: `min 1 (k · infEDist z Uᶜ)`. It vanishes off `U`, is at
most one, and grows by at most `k` times the distance. -/
noncomputable def openCutoff (U : Set Z) (k : ℝ≥0) (z : Z) : ℝ≥0∞ :=
  min 1 (k * infEDist z Uᶜ)

/-- The cut-off is measurable. -/
theorem measurable_openCutoff [OpensMeasurableSpace Z] (U : Set Z) (k : ℝ≥0) :
    Measurable (openCutoff U k) :=
  measurable_const.min (measurable_const.mul continuous_infEDist.measurable)

omit [MeasurableSpace Z] in
/-- The cut-off grows by at most `k` times the distance. -/
theorem openCutoff_le_add (U : Set Z) (k : ℝ≥0) (x y : Z) :
    openCutoff U k y ≤ openCutoff U k x + k * edist x y := by
  unfold openCutoff
  have h : (k : ℝ≥0∞) * infEDist y Uᶜ ≤ k * infEDist x Uᶜ + k * edist x y := by
    rw [← mul_add]
    gcongr
    rw [edist_comm]
    exact infEDist_le_infEDist_add_edist
  calc min 1 ((k : ℝ≥0∞) * infEDist y Uᶜ)
      ≤ min (1 + k * edist x y) (k * infEDist x Uᶜ + k * edist x y) :=
        min_le_min le_self_add h
    _ = min 1 (k * infEDist x Uᶜ) + k * edist x y := min_add_add_right _ _ _

omit [MeasurableSpace Z] in
/-- The cut-off is at most the indicator of the set. -/
theorem openCutoff_le_indicator (U : Set Z) (k : ℝ≥0) (z : Z) :
    openCutoff U k z ≤ U.indicator 1 z := by
  unfold openCutoff
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz]
    exact min_le_left _ _
  · rw [infEDist_zero_of_mem (show z ∈ Uᶜ from hz), mul_zero, min_eq_right zero_le_one]
    exact bot_le

omit [MeasurableSpace Z] in
/-- On the points at extended distance more than `k⁻¹` from the complement, the cut-off of
slope `k` is one. -/
theorem openCutoff_eq_one {U : Set Z} {k : ℕ} (hk : k ≠ 0) {z : Z}
    (hz : (k : ℝ≥0∞)⁻¹ < infEDist z Uᶜ) : openCutoff U k z = 1 := by
  unfold openCutoff
  apply min_eq_left
  have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
  calc (1 : ℝ≥0∞) = k * (k : ℝ≥0∞)⁻¹ := (ENNReal.mul_inv_cancel hk' (ENNReal.natCast_ne_top k)).symm
    _ ≤ k * infEDist z Uᶜ := by gcongr
    _ = ((k : ℝ≥0) : ℝ≥0∞) * infEDist z Uᶜ := by norm_cast

/-- Primal transport convergence gives the open-set portmanteau bound in eventual form: every
value below the limit mass of an open set is eventually exceeded. -/
theorem eventually_lt_measure_of_tendsto_wassersteinOnePrimal [OpensMeasurableSpace Z]
    {ι : Type*} {l : Filter ι} {αs : ι → ProbabilityMeasure Z} {α : ProbabilityMeasure Z}
    (h : Tendsto (fun i => wassersteinOnePrimal (αs i) α) l (𝓝 0)) {U : Set Z} (hU : IsOpen U)
    {c : ℝ≥0∞} (hc : c < (α : Measure Z) U) : ∀ᶠ i in l, c < (αs i : Measure Z) U := by
  let V (k : ℕ) : Set Z := {z | (k : ℝ≥0∞)⁻¹ < infEDist z Uᶜ}
  have hVm (k : ℕ) : MeasurableSet (V k) :=
    measurableSet_lt measurable_const continuous_infEDist.measurable
  have hVmono : Monotone V := by
    intro j k hjk z hz
    exact lt_of_le_of_lt (ENNReal.inv_le_inv.mpr (by exact_mod_cast hjk)) hz
  have hVU : ⋃ k, V k = U := by
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      by_contra hz
      have hk' : (k : ℝ≥0∞)⁻¹ < infEDist z Uᶜ := hk
      rw [infEDist_zero_of_mem (show z ∈ Uᶜ from hz)] at hk'
      exact ENNReal.not_lt_zero hk'
    · intro hz
      have hpos : 0 < infEDist z Uᶜ := by
        rw [infEDist_pos_iff_notMem_closure, hU.isClosed_compl.closure_eq]
        exact fun h => h hz
      exact ENNReal.exists_inv_nat_lt hpos.ne'
  have hlim : Tendsto (fun k => (α : Measure Z) (V k)) atTop (𝓝 ((α : Measure Z) U)) := by
    rw [← hVU]
    exact tendsto_measure_iUnion_atTop hVmono
  obtain ⟨k, hk1, hkc⟩ := ((eventually_ge_atTop 1).and (hlim.eventually_const_lt hc)).exists
  have hk0 : k ≠ 0 := by omega
  set a := ∫⁻ z, openCutoff U k z ∂(α : Measure Z) with ha
  have hca : c < a := by
    refine hkc.trans_le ?_
    rw [← lintegral_indicator_one (hVm k)]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ V k
    · rw [indicator_of_mem hz, openCutoff_eq_one hk0 hz]
      rfl
    · rw [indicator_of_notMem hz]
      exact bot_le
  have hsmall : Tendsto (fun i => ((k : ℝ≥0) : ℝ≥0∞) * wassersteinOnePrimal (αs i) α) l
      (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.coe_ne_top (r := (k : ℝ≥0))))
    rwa [mul_zero] at this
  filter_upwards [hsmall.eventually_lt_const (tsub_pos_of_lt hca)] with i hi
  have hbound : a ≤ (αs i : Measure Z) U + ((k : ℝ≥0) : ℝ≥0∞) * wassersteinOnePrimal (αs i) α := by
    refine (lintegral_le_lintegral_add_mul_wassersteinOnePrimal (αs i) α
      (measurable_openCutoff U k) (openCutoff_le_add U k)).trans ?_
    gcongr
    rw [← lintegral_indicator_one hU.measurableSet]
    exact lintegral_mono fun z => openCutoff_le_indicator U k z
  by_contra hle
  replace hle := not_lt.mp hle
  have : a < a := calc
    a ≤ (αs i : Measure Z) U + ((k : ℝ≥0) : ℝ≥0∞) * wassersteinOnePrimal (αs i) α := hbound
    _ < c + (a - c) := ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hle hi
    _ = a := add_tsub_cancel_of_le hca.le
  exact lt_irrefl a this

/-- Primal transport convergence gives the open-set portmanteau bound
`α(U) ≤ liminf αᵢ(U)` in any Borel pseudometric ambient. -/
theorem le_liminf_measure_open_of_tendsto_wassersteinOnePrimal [OpensMeasurableSpace Z]
    {ι : Type*} {l : Filter ι} {αs : ι → ProbabilityMeasure Z} {α : ProbabilityMeasure Z}
    (h : Tendsto (fun i => wassersteinOnePrimal (αs i) α) l (𝓝 0)) {U : Set Z}
    (hU : IsOpen U) : (α : Measure Z) U ≤ liminf (fun i => (αs i : Measure Z) U) l := by
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  exact le_liminf_of_le (by isBoundedDefault)
    ((eventually_lt_measure_of_tendsto_wassersteinOnePrimal h hU hc).mono fun _ hi => hi.le)

/-- Primal transport convergence implies weak convergence along countably generated filters,
in any Borel pseudometric ambient. -/
theorem tendsto_of_tendsto_wassersteinOnePrimal [OpensMeasurableSpace Z]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {αs : ι → ProbabilityMeasure Z}
    {α : ProbabilityMeasure Z} (h : Tendsto (fun i => wassersteinOnePrimal (αs i) α) l (𝓝 0)) :
    Tendsto αs l (𝓝 α) :=
  tendsto_of_forall_isOpen_le_liminf' fun _ hU =>
    le_liminf_measure_open_of_tendsto_wassersteinOnePrimal h hU
end MeasureTheory.ProbabilityMeasure
