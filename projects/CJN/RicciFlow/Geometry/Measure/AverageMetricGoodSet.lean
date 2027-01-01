/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith

/-! Finite positive-volume patches turn actual pairwise average metric
distortion into one measurable set with uniform pairwise comparison. The
family version chooses that set before every parameter, using the actual
supremum of the family distortion. No spatial Lipschitz bound is assumed. -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology
namespace RicciFlow.Geometry

private theorem abs_distance_error_le_of_anchor
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (F : α → β) {x y a : α} {ρ ε : ℝ} (ha : dist x a ≤ ρ)
    (hx : |dist (F a) (F x) - dist a x| ≤ ε)
    (hy : |dist (F a) (F y) - dist a y| ≤ ε) :
    |dist (F x) (F y) - dist x y| ≤ 2 * ρ + 2 * ε := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have h1 := dist_triangle (F x) (F a) (F y)
  have h2 := dist_triangle a x y
  have h3 := dist_triangle x a y
  have h4 := dist_triangle (F a) (F x) (F y)
  rw [dist_comm (F x) (F a)] at h1
  rw [dist_comm x a] at ha h3
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The actual supremum of metric distortion over any family of continuous
maps is measurable, even when the parameter set is uncountable. -/
theorem measurable_iSup_metric_distortion
    {α β T : Type*} [MetricSpace α] [MetricSpace β]
    [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    {F : T → α → β} (hF : ∀ t, Continuous (F t)) :
    Measurable (fun xy : α × α =>
      ⨆ t : T, ‖dist (F t xy.1) (F t xy.2) - dist xy.1 xy.2‖ₑ) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro t
  exact ((((hF t).comp continuous_fst).dist ((hF t).comp continuous_snd)).sub
    (continuous_fst.dist continuous_snd)).enorm.lowerSemicontinuous

/-- An averaged pairwise metric error yields a single measurable set with
uniform pairwise metric control. Anchors are selected from positive-volume
cover patches using the actual integral, then one discards their bad rows.
No spatial Lipschitz bound for the map is required. -/
theorem exists_uniform_metric_good_set_of_family_pair_integral
    {α β : Type*} [MetricSpace α] [MetricSpace β]
    [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {T : Type*} {F : T → α → β}
    (hD : Measurable (fun xy : α × α =>
      ⨆ t : T, ‖dist (F t xy.1) (F t xy.2) - dist xy.1 xy.2‖ₑ))
    {A S : Set α} (hS : MeasurableSet S) (hSA : S ⊆ A)
    {ι : Type*} [Fintype ι] (P : ι → Set α) (hP : ∀ i, MeasurableSet (P i))
    (hPA : ∀ i, P i ⊆ A) {m τ : ℝ≥0∞} (hm : ∀ i, m ≤ μ (P i))
    {ρ ε : ℝ} (hε : 0 < ε)
    (hcover : ∀ x ∈ S, ∃ i, ∀ z ∈ P i, dist x z ≤ ρ)
    (hsmall : (∫⁻ xy in A ×ˢ A,
      ⨆ t : T, ‖dist (F t xy.1) (F t xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) < τ * m) :
    ∃ G ⊆ S, MeasurableSet G ∧
      μ (S \ G) ≤ (Fintype.card ι : ℝ≥0∞) * (τ / ENNReal.ofReal ε) ∧
      ∀ t : T, ∀ x ∈ G, ∀ y ∈ G, |dist (F t x) (F t y) - dist x y| ≤ 2 * ρ + 2 * ε := by
  classical
  let D := fun xy : α × α =>
    ⨆ t : T, ‖dist (F t xy.1) (F t xy.2) - dist xy.1 xy.2‖ₑ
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
  let B := fun i => {x | ENNReal.ofReal ε ≤ D (a i, x)}
  have hB : ∀ i, MeasurableSet (B i) := fun i =>
    measurableSet_le measurable_const (hD.comp (measurable_const.prodMk measurable_id))
  let G := S \ ⋃ i, B i
  have hG : MeasurableSet G := hS.diff (MeasurableSet.iUnion hB)
  have hbad (i : ι) : (μ.restrict A) (B i) ≤ τ / ENNReal.ofReal ε := by
    have hh := meas_ge_le_lintegral_div
      (μ := μ.restrict A) (f := fun x => D (a i, x))
      (hD.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (ne_of_gt (ENNReal.ofReal_pos.mpr hε)) ENNReal.ofReal_ne_top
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
      _ ≤ ∑ _i : ι, τ / ENNReal.ofReal ε := Finset.sum_le_sum (fun i _ => hbad i)
      _ = _ := by simp
  · intro t x hx y hy
    obtain ⟨i, hi⟩ := hcover x hx.1
    have herr (z : α) (hz : z ∈ G) :
        |dist (F t (a i)) (F t z) - dist (a i) z| ≤ ε := by
      have hh : D (a i, z) < ENNReal.ofReal ε :=
        lt_of_not_ge (fun hb => hz.2 (mem_iUnion.mpr ⟨i, hb⟩))
      have hh' : ‖dist (F t (a i)) (F t z) - dist (a i) z‖ₑ < ENNReal.ofReal ε :=
        (le_iSup (fun t : T => ‖dist (F t (a i)) (F t z) - dist (a i) z‖ₑ) t).trans_lt hh
      rw [← ofReal_norm, Real.norm_eq_abs] at hh'
      exact ((ENNReal.ofReal_lt_ofReal_iff hε).mp hh').le
    exact abs_distance_error_le_of_anchor (F t) (hi (a i) (haP i)) (herr x hx) (herr y hy)

/-- An averaged pairwise metric error yields a single measurable set with
uniform pairwise metric control. Anchors are selected from positive-volume
cover patches using the actual integral, then one discards their bad rows.
No spatial Lipschitz bound for the map is required. -/
theorem exists_uniform_metric_good_set_of_pair_integral
    {α β : Type*} [MetricSpace α] [MetricSpace β]
    [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    {μ : Measure α} [SFinite μ] {F : α → β} (hF : Measurable F)
    {A S : Set α} (hS : MeasurableSet S) (hSA : S ⊆ A)
    {ι : Type*} [Fintype ι] (P : ι → Set α) (hP : ∀ i, MeasurableSet (P i))
    (hPA : ∀ i, P i ⊆ A) {m τ : ℝ≥0∞} (hm : ∀ i, m ≤ μ (P i))
    {ρ ε : ℝ} (hε : 0 < ε)
    (hcover : ∀ x ∈ S, ∃ i, ∀ z ∈ P i, dist x z ≤ ρ)
    (hsmall : (∫⁻ xy in A ×ˢ A,
      ‖dist (F xy.1) (F xy.2) - dist xy.1 xy.2‖ₑ ∂μ.prod μ) < τ * m) :
    ∃ G ⊆ S, MeasurableSet G ∧
      μ (S \ G) ≤ (Fintype.card ι : ℝ≥0∞) * (τ / ENNReal.ofReal ε) ∧
      ∀ x ∈ G, ∀ y ∈ G, |dist (F x) (F y) - dist x y| ≤ 2 * ρ + 2 * ε := by
  have hD : Measurable (fun xy : α × α =>
      ‖dist (F xy.1) (F xy.2) - dist xy.1 xy.2‖ₑ) :=
    (((hF.comp measurable_fst).dist (hF.comp measurable_snd)).sub
      (measurable_fst.dist measurable_snd)).enorm
  obtain ⟨G, hGS, hG, hbad, hmetric⟩ := exists_uniform_metric_good_set_of_family_pair_integral
    (F := fun _ : Unit => F) (by simpa using hD) hS hSA P hP hPA hm hε hcover
    (by simpa using hsmall)
  exact ⟨G, hGS, hG, hbad, hmetric Unit.unit⟩

end RicciFlow.Geometry
