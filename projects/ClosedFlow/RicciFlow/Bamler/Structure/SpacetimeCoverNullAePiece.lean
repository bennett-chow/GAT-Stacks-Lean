/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitSingularSliceNull

/-! # Almost-every-time slice nullity from a space-time cover (the Fubini step)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_SS_dimension_bound_limit` (b)
for almost every time (l.4996), proof l.5017, at `Δ = 1`. The cover of Theorem 15.28(a) is a
space-time cover: for each piece `U j` of a countable exhaustion, the part of `B` in `U j` is
covered by `N ≤ C r^{-n-2+Δ-η}` neighbourhoods `P*(q; r)`, `η < Δ`
(`SetSpaceTimeCoverAt`, the shape of `Thm1528StarCoverPoleStatement`). The pole mass bound
`PoleParabolicMassBoundAt` gives `μ_s(P*(q; r)_s) ≤ K r^n`, and the slice is empty unless
`|s - 𝔱(q)| ≤ r²`. So `∫ μ_s((B ∩ U j)_s) ds ≲ N K r^{n+2} ≲ r^{Δ-η} → 0`.

No measurability of `B` is needed: the times where the piece has mass `≥ 1/(m+1)` and the mass
constant is `≤ k` (`coverBadTimes`) lie in a superlevel set of a finite sum of interval
indicators, whose Lebesgue measure is bounded by Markov's inequality.

* `ae_sliceMass_eq_zero_of_spaceTimeCover`: for almost every `s ∈ T`, `μ_s(B_s) = 0`;
* `ae_kernel_eq_zero_of_spaceTimeCover`: for almost every `s < 𝔱(z)`, `ν_{z;s}(B_s) = 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow
open scoped ENNReal NNReal Topology

universe u
namespace RicciFlow.Bamler.Structure

variable {I : Set ℝ}

/-- **A space-time cover of `B` with exponent `Δ`** (Theorem 15.28(a), the form of
`Thm1528StarCoverPoleStatement`): countably many pieces `U j` cover `B`, each lies above a time
`a + σ` with `a ∈ I`, and for `0 < r ≤ r₀` the part of `B` in `U j` is covered by at most
`C₀ r^{-n-2+Δ-η}` neighbourhoods `P*(q; r)` centred in `U j`, for one `η < Δ`. -/
def SetSpaceTimeCoverAt (F : MetricFlow.{u} I) (B : Set F.SpaceTime) (n Δ : ℕ) : Prop :=
  ∃ U : ℕ → Set F.SpaceTime, B ⊆ ⋃ j, U j ∧
    ∀ j, ∃ a σ r₀ C₀ η : ℝ, a ∈ I ∧ 0 < σ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ η < (Δ : ℝ) ∧
      (∀ z ∈ U j, a + σ ≤ (z.time : ℝ)) ∧
      ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
        ∃ c : Finset F.SpaceTime, (c : Set F.SpaceTime) ⊆ U j ∧
          (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
          ∀ z ∈ U j, z ∈ B →
            ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
              z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- The times `s` at which the mass of every `P*(q; r)` above `a + σ`, `r² ≤ σ / 4`, is at most
`k r^n`, and the part of `B` in `U` has `μ_s`-mass at least `1 / (m + 1)`. -/
def coverBadTimes (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow) (B U : Set F.SpaceTime)
    (n : ℕ) (a σ : ℝ) (k m : ℕ) : Set ℝ :=
  {s | ∃ hs : s ∈ I,
    (∀ q : F.SpaceTime, a + σ ≤ (q.time : ℝ) → ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 →
      ∀ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
        (μ.probability ⟨s, hs⟩ : Measure (F.Slice ⟨s, hs⟩))
          {y | (⟨⟨s, hs⟩, y⟩ : F.SpaceTime) ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb} ≤
        ENNReal.ofReal ((k : ℝ) * (r : ℝ) ^ n)) ∧
    ((m : ℝ≥0∞) + 1)⁻¹ ≤ (μ.probability ⟨s, hs⟩ : Measure (F.Slice ⟨s, hs⟩))
      {y | (⟨⟨s, hs⟩, y⟩ : F.SpaceTime) ∈ B ∩ U}}

/-- **The Markov bound at one scale**: `|coverBadTimes| ≤ 2 (m + 1) k C₀ r^{Δ-η}`. -/
theorem volume_coverBadTimes_le (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (B U : Set F.SpaceTime) {n Δ : ℕ} (k m : ℕ) {a σ r₀ C₀ η : ℝ}
    (hUt : ∀ z ∈ U, a + σ ≤ (z.time : ℝ))
    (hc : ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
      ∃ c : Finset F.SpaceTime, (c : Set F.SpaceTime) ⊆ U ∧
        (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
        ∀ z ∈ U, z ∈ B →
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
            z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb)
    (r : ℝ≥0) (hr : (r : ℝ) ∈ Ioc (0 : ℝ) r₀) (hrσ : (r : ℝ) ^ 2 ≤ σ / 4) :
    volume (coverBadTimes F μ B U n a σ k m) ≤
      ENNReal.ofReal (((m : ℝ) + 1) * k * C₀ * 2 * (r : ℝ) ^ ((Δ : ℝ) - η)) := by
  obtain ⟨c, hcU, hcard, hcov⟩ := hc r hr
  have hr0 : 0 < (r : ℝ) := hr.1
  let J : F.SpaceTime → Set ℝ := fun q =>
    Icc ((q.time : ℝ) - (r : ℝ) ^ 2) ((q.time : ℝ) + (r : ℝ) ^ 2)
  let g : ℝ → ℝ≥0∞ := fun s =>
    ∑ q ∈ c, (J q).indicator (fun _ => ENNReal.ofReal ((k : ℝ) * (r : ℝ) ^ n)) s
  have hgq : ∀ q ∈ c,
      Measurable ((J q).indicator (fun _ => ENNReal.ofReal ((k : ℝ) * (r : ℝ) ^ n))) :=
    fun q _ => measurable_const.indicator measurableSet_Icc
  have hg : Measurable g := Finset.measurable_sum c hgq
  have hsub : coverBadTimes F μ B U n a σ k m ⊆ {s | ((m : ℝ≥0∞) + 1)⁻¹ ≤ g s} := by
    rintro s ⟨hs, hK, hlow⟩
    refine hlow.trans ?_
    let T : F.SpaceTime → Set (F.Slice ⟨s, hs⟩) := fun q =>
      {y | ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
        (⟨⟨s, hs⟩, y⟩ : F.SpaceTime) ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb}
    have hT : ∀ q ∈ c, (μ.probability ⟨s, hs⟩ : Measure (F.Slice ⟨s, hs⟩)) (T q) ≤
        (J q).indicator (fun _ => ENNReal.ofReal ((k : ℝ) * (r : ℝ) ^ n)) s := by
      intro q hq
      by_cases hsJ : s ∈ J q
      · rw [indicator_of_mem hsJ]
        by_cases hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I
        · have hTq : T q = {y | (⟨⟨s, hs⟩, y⟩ : F.SpaceTime) ∈
              F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb} := by
            ext y
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hb, h⟩⟩
          rw [hTq]
          exact hK q (hUt q (hcU hq)) r hrσ hb
        · have hTq : T q = ∅ := by
            ext y
            exact ⟨fun ⟨hb', _⟩ => absurd hb' hb, fun h => h.elim⟩
          rw [hTq, measure_empty]
          exact bot_le
      · rw [indicator_of_notMem hsJ, nonpos_iff_eq_zero]
        refine measure_mono_null (fun y hy => ?_) measure_empty
        obtain ⟨hb', hy1, hy2, -⟩ := hy
        have h1 : (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ s := hy1
        have h2 : s ≤ (q.time : ℝ) + ((r ^ 2 : ℝ≥0) : ℝ) := hy2
        push_cast at h1 h2
        exact absurd ⟨h1, h2⟩ hsJ
    calc (μ.probability ⟨s, hs⟩ : Measure (F.Slice ⟨s, hs⟩))
          {y | (⟨⟨s, hs⟩, y⟩ : F.SpaceTime) ∈ B ∩ U}
        ≤ (μ.probability ⟨s, hs⟩ : Measure (F.Slice ⟨s, hs⟩)) (⋃ q ∈ c, T q) := by
          refine measure_mono fun y hy => ?_
          obtain ⟨q, hq, hb, hyq⟩ := hcov _ hy.2 hy.1
          exact mem_iUnion₂.2 ⟨q, hq, hb, hyq⟩
      _ ≤ ∑ q ∈ c, (μ.probability ⟨s, hs⟩ : Measure (F.Slice ⟨s, hs⟩)) (T q) :=
          measure_biUnion_finset_le _ _
      _ ≤ g s := Finset.sum_le_sum hT
  have hm0 : ((m : ℝ≥0∞) + 1)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (by simp)
  have hmT : ((m : ℝ≥0∞) + 1)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by simp)
  have hint : ∫⁻ s, g s = ∑ q ∈ c,
      ENNReal.ofReal ((k : ℝ) * (r : ℝ) ^ n) * ENNReal.ofReal (2 * (r : ℝ) ^ 2) := by
    simp only [g]
    rw [lintegral_finsetSum c hgq]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      show (q.time : ℝ) + (r : ℝ) ^ 2 - ((q.time : ℝ) - (r : ℝ) ^ 2) = 2 * (r : ℝ) ^ 2 by ring]
  refine (measure_mono hsub).trans
    ((meas_ge_le_lintegral_div hg.aemeasurable hm0 hmT).trans ?_)
  have hL : (∑ q ∈ c, ENNReal.ofReal ((k : ℝ) * (r : ℝ) ^ n) * ENNReal.ofReal (2 * (r : ℝ) ^ 2)) /
      ((m : ℝ≥0∞) + 1)⁻¹ =
      ENNReal.ofReal (((m : ℝ) + 1) * ((c.card : ℝ) * ((k : ℝ) * (r : ℝ) ^ n *
        (2 * (r : ℝ) ^ 2)))) := by
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, inv_inv,
      ENNReal.ofReal_mul (p := (m : ℝ) + 1) (by positivity),
      ENNReal.ofReal_mul (p := (c.card : ℝ)) (by positivity),
      ENNReal.ofReal_mul (p := (k : ℝ) * (r : ℝ) ^ n) (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [hint, hL]
  refine ENNReal.ofReal_le_ofReal ?_
  have key : (r : ℝ) ^ n * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) * (r : ℝ) ^ 2 =
      (r : ℝ) ^ ((Δ : ℝ) - η) := by
    rw [← Real.rpow_natCast (r : ℝ) n, ← Real.rpow_add hr0, ← Real.rpow_two,
      ← Real.rpow_add hr0]
    congr 1
    ring
  calc ((m : ℝ) + 1) * ((c.card : ℝ) * ((k : ℝ) * (r : ℝ) ^ n * (2 * (r : ℝ) ^ 2)))
      = (((m : ℝ) + 1) * k * 2 * ((r : ℝ) ^ n * (r : ℝ) ^ 2)) * c.card := by ring
    _ ≤ (((m : ℝ) + 1) * k * 2 * ((r : ℝ) ^ n * (r : ℝ) ^ 2)) *
        (C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η)) :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = ((m : ℝ) + 1) * k * C₀ * 2 *
        ((r : ℝ) ^ n * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) * (r : ℝ) ^ 2) := by ring
    _ = ((m : ℝ) + 1) * k * C₀ * 2 * (r : ℝ) ^ ((Δ : ℝ) - η) := by rw [key]

/-- **The bad times of one piece are Lebesgue-null**: let `r → 0` in
`volume_coverBadTimes_le`, since `Δ - η > 0`. -/
theorem volume_coverBadTimes_eq_zero (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    (B U : Set F.SpaceTime) {n Δ : ℕ} (k m : ℕ) {a σ r₀ C₀ η : ℝ} (hσ : 0 < σ)
    (hr₀ : 0 < r₀) (hηΔ : η < (Δ : ℝ)) (hUt : ∀ z ∈ U, a + σ ≤ (z.time : ℝ))
    (hc : ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
      ∃ c : Finset F.SpaceTime, (c : Set F.SpaceTime) ⊆ U ∧
        (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
        ∀ z ∈ U, z ∈ B →
          ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I,
            z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) :
    volume (coverBadTimes F μ B U n a σ k m) = 0 := by
  have hp : 0 < (Δ : ℝ) - η := sub_pos.2 hηΔ
  have htend : Tendsto (fun r : ℝ =>
      ENNReal.ofReal (((m : ℝ) + 1) * k * C₀ * 2 * r ^ ((Δ : ℝ) - η))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => ((m : ℝ) + 1) * k * C₀ * 2 * r ^ ((Δ : ℝ) - η)) (𝓝 0)
        (𝓝 (((m : ℝ) + 1) * k * C₀ * 2 * (0 : ℝ) ^ ((Δ : ℝ) - η))) :=
      (Real.continuousAt_rpow_const 0 _ (Or.inr hp.le)).tendsto.const_mul _
    rw [Real.zero_rpow hp.ne', mul_zero] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_pow 2).tendsto (0 : ℝ)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 < σ / 4 :=
    (hsq.eventually (gt_mem_nhds (by positivity))).filter_mono nhdsWithin_le_nhds
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto htend ?_)
  filter_upwards [hev, Ioo_mem_nhdsGT hr₀] with r hr2 hr
  have hcoe : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.1.le
  have h := volume_coverBadTimes_le F μ B U k m hUt hc r.toNNReal
    ⟨by rw [hcoe]; exact hr.1, by rw [hcoe]; exact hr.2.le⟩ (by rw [hcoe]; exact hr2.le)
  rwa [hcoe] at h

/-- **Almost-every-time slice nullity from a space-time cover.** If the pole mass bound holds at
every time of `T` and `B` has a space-time cover with exponent `Δ`, then for almost every
`s ∈ T`, `μ_s(B_s) = 0`. No measurability of `B` is assumed. -/
theorem ae_sliceMass_eq_zero_of_spaceTimeCover (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (B : Set F.SpaceTime) {n Δ : ℕ} (T : Set ℝ)
    (hmass : ∀ t : I, (t : ℝ) ∈ T → PoleParabolicMassBoundAt F μ n t)
    (hcover : SetSpaceTimeCoverAt F B n Δ) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ I, s ∈ T →
      (μ.probability ⟨s, hs⟩ : Measure (F.Slice ⟨s, hs⟩))
        {x | (⟨⟨s, hs⟩, x⟩ : F.SpaceTime) ∈ B} = 0 := by
  obtain ⟨U, hBU, hU⟩ := hcover
  choose a σ r₀ C₀ η ha hσ hr₀ _hC₀ hηΔ hUt hc using hU
  rw [ae_iff]
  refine measure_mono_null
    (t := ⋃ j, ⋃ k : ℕ, ⋃ m : ℕ, coverBadTimes F μ B (U j) n (a j) (σ j) k m) ?_
    (measure_iUnion_null fun j => measure_iUnion_null fun k => measure_iUnion_null fun m =>
      volume_coverBadTimes_eq_zero F μ B (U j) k m (hσ j) (hr₀ j) (hηΔ j) (hUt j) (hc j))
  intro s hs
  simp only [Set.mem_ofPred_eq, not_forall] at hs
  obtain ⟨hsI, hsT, hne⟩ := hs
  have hj : ∃ j, (μ.probability ⟨s, hsI⟩ : Measure (F.Slice ⟨s, hsI⟩))
      {x | (⟨⟨s, hsI⟩, x⟩ : F.SpaceTime) ∈ B ∩ U j} ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null hcon)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hBU hx)
    exact mem_iUnion.2 ⟨j, hx, hj⟩
  obtain ⟨j, hj⟩ := hj
  obtain ⟨Cm, _hCm, hCmb⟩ := hmass ⟨s, hsI⟩ hsT (a j) (ha j) (σ j) (hσ j)
  obtain ⟨k, hk⟩ := exists_nat_ge Cm
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hj
  refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨m, hsI, ?_, ?_⟩⟩⟩
  · intro q hq r hr hb
    obtain ⟨_, hle⟩ := hCmb q hq r hr
    exact hle.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hk (by positivity)))
  · exact (ENNReal.inv_le_inv.2 le_self_add).trans hm.le

/-- **Almost-every-time kernel nullity from a space-time cover.** If the pole mass bound holds
at every time below a later time and `B` has a space-time cover, then for every `z`, for almost
every `s < 𝔱(z)`, `ν_{z;s}(B_s) = 0` (via journal Definition 3.19). -/
theorem ae_kernel_eq_zero_of_spaceTimeCover (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (B : Set F.SpaceTime) {n Δ : ℕ}
    (hmass : ∀ t : I, (∃ t' ∈ I, (t : ℝ) < t') → PoleParabolicMassBoundAt F μ n t)
    (hcover : SetSpaceTimeCoverAt F B n Δ) (z : F.SpaceTime) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ I, ∀ hlt : s < (z.time : ℝ),
      F.kernel ⟨s, hs⟩ z.time (show s ≤ (z.time : ℝ) from hlt.le) z.point
        {y | (⟨⟨s, hs⟩, y⟩ : F.SpaceTime) ∈ B} = 0 := by
  filter_upwards [ae_sliceMass_eq_zero_of_spaceTimeCover F μ B (Iio (z.time : ℝ))
    (fun t ht => hmass t ⟨z.time, z.time.2, ht⟩) hcover] with s h hs hlt
  exact (μ.measure_eq_zero_iff_isMeasureZeroSubset (t := ⟨s, hs⟩) (s := z.time) hlt _).1
    (h hs hlt) z.time hlt z.point

end RicciFlow.Bamler.Structure
