/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.EnergyDensityLimit
import HarmonicMaps.Analysis.Sobolev.RegularizedEnergyCenter
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Same good pieces with uniform original energy drops

Actual stationarity gives pointwise decay of two-step dyadic drops. Egorov
and monotonicity give uniform decay at every small positive radius on
countably many measurable pieces covering almost all of a finite-measure
center set. The pieces precede every later moving-center or blow-up sequence.
The measure may be singular; no doubling or differentiation property of it
is used here.
-/

section

open Set Filter Metric MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace DeGiorgi

private theorem doubling_drop_le_dyadic_drop
    {f : ℝ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hm : MonotoneOn f (Ioc 0 ρ)) (N : ℕ)
    {s : ℝ} (hs : 0 < s) (hsN : s ≤ ρ * (1 / 2 : ℝ) ^ N / 2) :
    ∃ n : ℕ, N ≤ n ∧ 0 ≤ f (2 * s) - f s ∧
      f (2 * s) - f s ≤
        f (ρ * (1 / 2 : ℝ) ^ n) - f (ρ * (1 / 2 : ℝ) ^ (n + 2)) := by
  have hp (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hp1 (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hxN : 2 * s / ρ ≤ (1 / 2 : ℝ) ^ N := by
    apply (div_le_iff₀ hρ).mpr
    nlinarith only [hsN]
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one
    (div_pos (mul_pos (by norm_num) hs) hρ) (hxN.trans (hp1 N))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hNn : N ≤ n := by
    by_contra hn
    have hh : n + 1 ≤ N := by omega
    have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hh
    exact (not_lt_of_ge (hxN.trans hpow)) hlo
  have hupper : 2 * s ≤ ρ * (1 / 2 : ℝ) ^ n := by
    simpa only [mul_comm] using (div_le_iff₀ hρ).mp hhi
  have hlower : ρ * (1 / 2 : ℝ) ^ (n + 2) ≤ s := by
    have hh := (lt_div_iff₀ hρ).mp hlo
    have heq : ρ * (1 / 2 : ℝ) ^ (n + 2) =
        ((1 / 2 : ℝ) ^ (n + 1) * ρ) / 2 := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
      ring
    rw [heq]
    linarith only [hh]
  have ha : ρ * (1 / 2 : ℝ) ^ n ≤ ρ :=
    mul_le_of_le_one_right hρ.le (hp1 n)
  have h2s : 2 * s ≤ ρ := hupper.trans ha
  have hsρ : s ≤ ρ := by linarith only [h2s, hs]
  have hlρ : ρ * (1 / 2 : ℝ) ^ (n + 2) ≤ ρ :=
    mul_le_of_le_one_right hρ.le (hp1 (n + 2))
  refine ⟨n, hNn, sub_nonneg.mpr (hm ⟨hs, hsρ⟩
    ⟨by positivity, h2s⟩ (by linarith only [hs])), ?_⟩
  exact sub_le_sub
    (hm ⟨by positivity, h2s⟩ ⟨mul_pos hρ (hp n), ha⟩ hupper)
    (hm ⟨mul_pos hρ (hp (n + 2)), hlρ⟩ ⟨hs, hsρ⟩ hlower)

private theorem exists_large_set_uniform_regularized_doubling_drop
    {d n : ℕ} {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (hsource : ∀ y ∈ S, ball y ρ ⊆ Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (hSfin : μ S ≠ ∞) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ G ⊆ S, MeasurableSet G ∧ μ (S \ G) ≤ η ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ / 2 ∧
        ∀ y ∈ G, ∀ s : ℝ, 0 < s → s ≤ δ →
          0 ≤ regularizedDirichletEnergy hu y (2 * s) - regularizedDirichletEnergy hu y s ∧
          regularizedDirichletEnergy hu y (2 * s) - regularizedDirichletEnergy hu y s < ε := by
  let g (i : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
    regularizedDirichletEnergy hu y (ρ * (1 / 2 : ℝ) ^ i) -
      regularizedDirichletEnergy hu y (ρ * (1 / 2 : ℝ) ^ (i + 2))
  have hgm (i : ℕ) : StronglyMeasurable (g i) :=
    ((continuous_regularizedDirichletEnergy_center hu _).sub
      (continuous_regularizedDirichletEnergy_center hu _)).stronglyMeasurable
  have hglim (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ S) :
      Tendsto (fun i => g i y) atTop (𝓝 0) := by
    have hr (i : ℕ) : 0 < ρ * (1 / 2 : ℝ) ^ i := by positivity
    have ht : Tendsto (fun i : ℕ => ρ * (1 / 2 : ℝ) ^ i) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ρ
    have hdrop := h.tendsto_regularizedEnergy_scale_sub hΩ hΩb y hρ
      (hsource y hy) hr ht (by norm_num : (0 : ℝ) < 1 / 4) zero_lt_one
    have heq (i : ℕ) : (1 / 4 : ℝ) * (ρ * (1 / 2 : ℝ) ^ i) =
        ρ * (1 / 2 : ℝ) ^ (i + 2) := by
      rw [pow_add]
      norm_num
      ring
    simpa only [g, one_mul, heq] using hdrop
  obtain ⟨bad, _hbadS, hbad, hbadμ, hgood⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto hgm stronglyMeasurable_const
      hS hSfin (Eventually.of_forall fun y hy => hglim y hy) hη
  refine ⟨S \ bad, sdiff_subset, hS.diff hbad, ?_, ?_⟩
  · exact (measure_mono (by intro y hy; simp only [Set.mem_sdiff] at hy ⊢; tauto)).trans hbadμ
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformlyOn_iff.mp hgood) ε hε)
    refine ⟨ρ * (1 / 2 : ℝ) ^ N / 2, by positivity, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hρ.le
          (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) (by norm_num)
    · intro y hy s hs hsN
      obtain ⟨i, hi, hnonneg, hbound⟩ := doubling_drop_le_dyadic_drop hρ
        (h.monotoneOn_regularizedDirichletEnergy hΩ hΩb y (hsource y hy.1)) N hs hsN
      have hsmall := hN i hi y hy
      have hgε : g i y < ε := by
        exact (le_abs_self (g i y)).trans_lt (by
          simpa only [Real.dist_eq, zero_sub, abs_neg] using hsmall)
      exact ⟨hnonneg, hbound.trans_lt hgε⟩

/-- A finite-measure measurable center set with a common actual source margin
is covered almost everywhere by countably many SAME measurable pieces on
which the original doubling drops tend uniformly to zero at all positive
small radii. The pieces are chosen before any sequence of radii or centers. -/
theorem IsDomainStationary.exists_countable_cover_uniform_regularized_doubling_drop
    {d n : ℕ} {Ω S : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω}
    (h : IsDomainStationary hu) (hΩ : MeasurableSet Ω)
    (hΩb : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (hsource : ∀ y ∈ S, ball y ρ ⊆ Ω)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S)
    (hSfin : μ S ≠ ∞) :
    ∃ G : ℕ → Set (EuclideanSpace ℝ (Fin d)),
      (∀ j, G j ⊆ S ∧ MeasurableSet (G j)) ∧ μ (S \ ⋃ j, G j) = 0 ∧
      ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ / 2 ∧
        ∀ y ∈ G j, ∀ s : ℝ, 0 < s → s ≤ δ →
          0 ≤ regularizedDirichletEnergy hu y (2 * s) - regularizedDirichletEnergy hu y s ∧
          regularizedDirichletEnergy hu y (2 * s) - regularizedDirichletEnergy hu y s < ε := by
  have hpos (j : ℕ) : 0 < ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by positivity
  choose G hGS hGm hGsmall hGunif using fun j : ℕ =>
    exists_large_set_uniform_regularized_doubling_drop h hΩ hΩb hρ hsource μ hS hSfin
      (hpos j)
  refine ⟨G, fun j => ⟨hGS j, hGm j⟩, ?_, hGunif⟩
  have hbound (j : ℕ) : μ (S \ ⋃ j, G j) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) :=
    (measure_mono (sdiff_subset_sdiff_right (subset_iUnion G j))).trans (hGsmall j)
  have hzero : Tendsto (fun j : ℕ => ENNReal.ofReal ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
  exact le_antisymm (ge_of_tendsto hzero (Eventually.of_forall hbound)) bot_le

end DeGiorgi
end

end
