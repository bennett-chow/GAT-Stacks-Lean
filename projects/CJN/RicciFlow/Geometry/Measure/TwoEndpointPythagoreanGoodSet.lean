/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.AveragePairGoodSet
import RicciFlow.Geometry.Metric.TwoEndpointPythagoreanVariation

/-! Measurable two-endpoint costs and uniform selection from finite anchors. -/

noncomputable section
open Set _root_.MeasureTheory
open scoped ENNReal Topology
namespace RicciFlow.Geometry
/-- The actual time-supremum mixed Pythagorean error is measurable on
a measurable coordinate domain. Only local continuity of the potential
is required; the time family may be uncountable. -/
theorem measurable_indicator_iSup_two_endpoint_pythagorean_defect
    {α T : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
    [SecondCountableTopology α] [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    {A : Set α} (hA : MeasurableSet A) {f : α → ℝ} (hf : ContinuousOn f A)
    {F F₂ : T → α → α} (hF : ∀ t, Measurable (F t)) (hF₂ : ∀ t, Measurable (F₂ t))
    (hFt : ∀ x, Continuous (fun t => F t x))
    (hF₂t : ∀ x, Continuous (fun t => F₂ t x))
    {time : T → ℝ} (htime : Continuous time) :
    Measurable ((A ×ˢ A).indicator (fun xy : α × α => ⨆ t : T,
      ‖dist (F t xy.1) (F₂ t xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        time t * (f xy.1 - f xy.2) - time t ^ 2 / 2‖ₑ)) := by
  classical
  let fA := A.indicator f
  have hfA : Measurable fA :=
    hf.measurable_piecewise continuous_const.continuousOn hA
  have hsup : Measurable (fun xy : α × α => ⨆ t : T,
      ‖dist (F t xy.1) (F₂ t xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        time t * (fA xy.1 - fA xy.2) - time t ^ 2 / 2‖ₑ) := by
    let V := fun (t : T) (xy : α × α) =>
      ‖dist (F t xy.1) (F₂ t xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        time t * (fA xy.1 - fA xy.2) - time t ^ 2 / 2‖ₑ
    have hm : ∀ t, Measurable (V t) := by
      intro t
      exact ((((((hF t).comp measurable_fst).dist
        ((hF₂ t).comp measurable_snd)).pow_const 2).div_const 2).sub
        (((measurable_fst.dist measurable_snd).pow_const 2).div_const 2) |>.sub
          (measurable_const.mul ((hfA.comp measurable_fst).sub (hfA.comp measurable_snd)))
          |>.sub measurable_const).enorm
    have hc : ∀ xy, LowerSemicontinuous (fun t => V t xy) := by
      intro xy
      exact (((((hFt xy.1).dist (hF₂t xy.2)).pow 2).div_const 2).sub continuous_const
        |>.sub (htime.mul continuous_const) |>.sub ((htime.pow 2).div_const 2)).enorm
          |>.lowerSemicontinuous
    convert measurable_iSup_of_lowerSemicontinuous hm hc using 1
    funext xy
    simp only [iSup_apply, V]
  convert hsup.indicator (hA.prod hA) using 1
  funext xy
  by_cases hxy : xy ∈ A ×ˢ A
  · simp only [indicator_of_mem hxy, fA, indicator_of_mem hxy.1, indicator_of_mem hxy.2]
  · simp only [indicator_of_notMem hxy]
end RicciFlow.Geometry
namespace RicciFlow.Geometry
open Set _root_.MeasureTheory
open scoped ENNReal Topology
/-- Actual averaged mixed Pythagorean errors give a uniform comparison
on one measurable set when finite positive-volume patches lie in an
already controlled set for the same flow. -/
theorem exists_uniform_two_endpoint_pythagorean_good_set_of_pair_integral
    {α T : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] (F F₂ : T → α → α) (f : α → ℝ) (time : T → ℝ)
    {A S K : Set α} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hSK : S ⊆ K) (hKA : K ⊆ A)
    (hD : Measurable ((A ×ˢ A).indicator (fun xy : α × α => ⨆ t : T,
      ‖dist (F t xy.1) (F₂ t xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        time t * (f xy.1 - f xy.2) - time t ^ 2 / 2‖ₑ)))
    {ι : Type*} [Fintype ι] (P : ι → Set α) (hP : ∀ i, MeasurableSet (P i))
    (hPK : ∀ i, P i ⊆ K) {m τ : ℝ≥0∞} (hm : ∀ i, m ≤ μ (P i))
    {B T₀ L ρ σ ε : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T₀) (hL : 0 ≤ L)
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hε : 0 < ε)
    (htime : ∀ t, |time t| ≤ T₀)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ B)
    (hFdiam : ∀ t, ∀ x ∈ K, ∀ y ∈ K, dist (F t x) (F₂ t y) ≤ B)
    (hmetric : ∀ t, ∀ x ∈ K, ∀ z ∈ K, dist (F t x) (F t z) ≤ dist x z + σ)
    (hf : ∀ x ∈ K, ∀ z ∈ K, |f x - f z| ≤ L * dist x z)
    (hcover : ∀ x ∈ S, ∃ i, ∀ z ∈ P i, dist x z ≤ ρ)
    (hsmall : (∫⁻ xy in A ×ˢ A, ⨆ t : T,
      ‖dist (F t xy.1) (F₂ t xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
        time t * (f xy.1 - f xy.2) - time t ^ 2 / 2‖ₑ ∂μ.prod μ) < τ * m) :
    ∃ G ⊆ S, MeasurableSet G ∧ μ (S \ G) ≤
      (Fintype.card ι : ℝ≥0∞) * (τ / ENNReal.ofReal ε) ∧
      ∀ t : T, ∀ x ∈ G, ∀ y ∈ G,
        |dist (F t x) (F₂ t y) ^ 2 / 2 - dist x y ^ 2 / 2 -
          time t * (f x - f y) - time t ^ 2 / 2| ≤
            ε + (2 * B + T₀ * L) * ρ + B * σ := by
  classical
  let V := fun (t : T) (xy : α × α) =>
    dist (F t xy.1) (F₂ t xy.2) ^ 2 / 2 - dist xy.1 xy.2 ^ 2 / 2 -
      time t * (f xy.1 - f xy.2) - time t ^ 2 / 2
  let D := (A ×ˢ A).indicator (fun xy : α × α => ⨆ t : T, ‖V t xy‖ₑ)
  let ω := (2 * B + T₀ * L) * ρ + B * σ
  have hω : 0 ≤ ω := by positivity
  have hregular : ∀ x ∈ S, ∀ z ∈ K, ∀ y ∈ S,
      dist x z ≤ ρ → D (x, y) ≤ D (z, y) + ENNReal.ofReal ω := by
    intro x hx z hz y hy hclose
    have hxK := hSK hx
    have hyK := hSK hy
    dsimp only [D]
    rw [indicator_of_mem (show (x, y) ∈ A ×ˢ A from ⟨hKA hxK, hKA hyK⟩),
      indicator_of_mem (show (z, y) ∈ A ×ˢ A from ⟨hKA hz, hKA hyK⟩)]
    apply iSup_le
    intro t
    have hh := abs_two_endpoint_pythagorean_defect_le_of_anchor (F t) (F₂ t) f x z y hB hT hL
      (hFdiam t x hxK y hyK) (hFdiam t z hz y hyK)
      (hdiam x hxK y hyK) (hdiam z hz y hyK) (hmetric t x hxK z hz)
      (hf x hxK z hz) (htime t) hclose
    have he : ‖V t (x, y)‖ₑ ≤ ‖V t (z, y)‖ₑ + ENNReal.ofReal ω := by
      simp only [← ofReal_norm, Real.norm_eq_abs]
      rw [← ENNReal.ofReal_add (abs_nonneg _) hω]
      apply ENNReal.ofReal_le_ofReal
      simpa only [V, ω, add_assoc] using hh
    exact he.trans (add_le_add (le_iSup (fun t : T => ‖V t (z, y)‖ₑ) t) le_rfl)
  have hsmall' : (∫⁻ xy in A ×ˢ A, D xy ∂μ.prod μ) < τ * m := by
    have heq : (∫⁻ xy in A ×ˢ A, D xy ∂μ.prod μ) =
        ∫⁻ xy in A ×ˢ A, ⨆ t : T, ‖V t xy‖ₑ ∂μ.prod μ :=
      setLIntegral_congr_fun (hA.prod hA) (fun xy hxy => indicator_of_mem hxy _)
    rw [heq]
    exact hsmall
  obtain ⟨G, hGS, hG, hbad, hgood⟩ := exists_uniform_pair_good_set_of_integral hD hS
    (hSK.trans hKA) P hP (fun i => (hPK i).trans hKA) hPK hm
    (ne_of_gt (ENNReal.ofReal_pos.mpr hε)) ENNReal.ofReal_ne_top hcover hregular hsmall'
  refine ⟨G, hGS, hG, hbad, ?_⟩
  intro t x hx y hy
  have hh := hgood x hx y hy
  change D (x, y) ≤ ENNReal.ofReal ε + ENNReal.ofReal ω at hh
  dsimp only [D] at hh
  rw [indicator_of_mem (show (x, y) ∈ A ×ˢ A from
    ⟨hKA (hSK (hGS hx)), hKA (hSK (hGS hy))⟩)] at hh
  have he := (le_iSup (fun t : T => ‖V t (x, y)‖ₑ) t).trans hh
  rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_add hε.le hω] at he
  have hv := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε + ω)).mp he
  simpa only [V, ω, add_assoc] using hv
end RicciFlow.Geometry
