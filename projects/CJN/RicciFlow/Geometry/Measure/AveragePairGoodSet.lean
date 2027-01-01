/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Measure.AverageMetricGoodSet

/-! Finite positive-volume anchors upgrade an actual averaged pair cost
to uniform bounds when its local first-endpoint variation is controlled. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology
namespace RicciFlow.Geometry
/-- Positive-volume patches and a local modulus in the first endpoint turn
an averaged pair cost into one large measurable set with uniform pair bounds. -/
theorem exists_uniform_pair_good_set_of_integral
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {D : α × α → ℝ≥0∞} (hD : Measurable D)
    {A S K : Set α} (hS : MeasurableSet S) (hSA : S ⊆ A)
    {ι : Type*} [Fintype ι] (P : ι → Set α) (hP : ∀ i, MeasurableSet (P i))
    (hPA : ∀ i, P i ⊆ A) (hPK : ∀ i, P i ⊆ K)
    {m τ ε ω : ℝ≥0∞} (hm : ∀ i, m ≤ μ (P i)) (hε : ε ≠ 0) (hεtop : ε ≠ ∞)
    {ρ : ℝ} (hcover : ∀ x ∈ S, ∃ i, ∀ z ∈ P i, dist x z ≤ ρ)
    (hregular : ∀ x ∈ S, ∀ z ∈ K, ∀ y ∈ S,
      dist x z ≤ ρ → D (x, y) ≤ D (z, y) + ω)
    (hsmall : (∫⁻ xy in A ×ˢ A, D xy ∂μ.prod μ) < τ * m) :
    ∃ G ⊆ S, MeasurableSet G ∧ μ (S \ G) ≤ (Fintype.card ι : ℝ≥0∞) * (τ / ε) ∧
      ∀ x ∈ G, ∀ y ∈ G, D (x, y) ≤ ε + ω := by
  classical
  let row := fun x => ∫⁻ y in A, D (x, y) ∂μ
  have hrows : ∫⁻ x in A, row x ∂μ < τ * m := by
    rw [setLIntegral_prod D hD.aemeasurable] at hsmall
    exact hsmall
  have ha : ∀ i, ∃ z ∈ P i, row z < τ := by
    intro i
    by_contra hn
    have hn' : ∀ z ∈ P i, τ ≤ row z := by simpa only [not_exists, not_and, not_lt] using hn
    have hh : τ * m ≤ ∫⁻ z in A, row z ∂μ := calc
      _ ≤ τ * μ (P i) := mul_le_mul' le_rfl (hm i)
      _ = ∫⁻ _z in P i, τ ∂μ := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ z in P i, row z ∂μ := setLIntegral_mono' (hP i) hn'
      _ ≤ _ := lintegral_mono_set (hPA i)
    exact not_lt_of_ge hh hrows
  choose a haP harow using ha
  let B := fun i => {x | ε ≤ D (a i, x)}
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    measurableSet_le measurable_const (hD.comp (measurable_const.prodMk measurable_id))
  let G := S \ ⋃ i, B i
  have hG : MeasurableSet G := hS.diff (MeasurableSet.iUnion hB)
  have hbad (i : ι) : (μ.restrict A) (B i) ≤ τ / ε := by
    have hh := meas_ge_le_lintegral_div
      (μ := μ.restrict A) (f := fun x => D (a i, x))
      (hD.comp (measurable_const.prodMk measurable_id)).aemeasurable
      hε hεtop
    exact hh.trans (ENNReal.div_le_div_right (harow i).le _)
  refine ⟨G, sdiff_subset, hG, ?_, ?_⟩
  · have hset : S \ G ⊆ (⋃ i, B i) ∩ A := by
      intro x hx
      have hxB : x ∈ ⋃ i, B i := by
        by_contra hn
        exact hx.2 ⟨hx.1, hn⟩
      exact ⟨hxB, hSA hx.1⟩
    apply (measure_mono hset).trans
    rw [← Measure.restrict_apply (MeasurableSet.iUnion hB)]
    calc
      _ ≤ ∑' i, (μ.restrict A) (B i) := measure_iUnion_le _
      _ = ∑ i, (μ.restrict A) (B i) := tsum_fintype _
      _ ≤ ∑ _i : ι, τ / ε := Finset.sum_le_sum (fun i _ => hbad i)
      _ = _ := by simp
  · intro x hx y hy
    obtain ⟨i, hi⟩ := hcover x hx.1
    have herr : D (a i, y) < ε :=
      lt_of_not_ge (fun hb => hy.2 (mem_iUnion.mpr ⟨i, hb⟩))
    exact (hregular x hx.1 (a i) (hPK i (haP i)) y hy.1
      (hi (a i) (haP i))).trans (add_le_add herr.le le_rfl)
end RicciFlow.Geometry
