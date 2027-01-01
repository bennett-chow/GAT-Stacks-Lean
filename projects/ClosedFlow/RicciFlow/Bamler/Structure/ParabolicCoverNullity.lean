/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhood
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! # Local nullity of the original-limit radius-zero set

Finite sublevel covers and the all-center terminal-probability estimate give
measurable real-time majorants.  Their integrated decay yields almost-everywhere
nullity; the stronger pointwise decay yields nullity at every time in the band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal BigOperators

attribute [local instance] Classical.propDecidable

universe u v
namespace RicciFlow.Bamler.Structure

private theorem exists_measurable_conull_zero_set_of_measurable_majorants
    (f : ℝ → ℝ≥0∞) (b : ℕ → ℝ → ℝ≥0∞)
    (hb : ∀ j, Measurable (b j))
    (hdom : ∀ j t, f t ≤ b j t)
    (hint : Tendsto (fun j => ∫⁻ t, b j t) atTop (𝓝 0)) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧ ∀ t ∈ G, f t = 0 := by
  let g : ℝ → ℝ≥0∞ := fun t => ⨅ j, b j t
  have hg : Measurable g := Measurable.iInf hb
  have hfg (t : ℝ) : f t ≤ g t := le_iInf fun j => hdom j t
  have hgb (j : ℕ) : (∫⁻ t, g t) ≤ ∫⁻ t, b j t :=
    lintegral_mono fun t => iInf_le (fun k => b k t) j
  have hgint : (∫⁻ t, g t) = 0 :=
    le_antisymm (ge_of_tendsto' hint hgb) bot_le
  have hgae : g =ᵐ[volume] 0 := (lintegral_eq_zero_iff hg).mp hgint
  let G : Set ℝ := {t | g t = 0}
  refine ⟨G, measurableSet_eq_fun hg measurable_const, ?_, ?_⟩
  · exact mem_ae_iff.mp hgae
  · intro t ht
    exact le_antisymm (hfg t |>.trans_eq ht) bot_le

private theorem finite_parabolic_cover_mass_interval_majorant
    {I : Set ℝ} (F : MetricFlow.{u} I)
    (mu : ∀ s : I, Measure (F.Slice s))
    (E : Set F.SpaceTime) (J : Set ℝ)
    (c : Finset F.SpaceTime) (r : ℝ≥0) (M : ℝ≥0∞)
    (hbase : ∀ q ∈ c, (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I)
    (hcover : ∀ z ∈ E, ∃ q, ∃ hq : q ∈ c,
      z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) (hbase q hq))
    (hEtime : ∀ z ∈ E, (z.time : ℝ) ∈ J)
    (hmass : ∀ q, ∀ hq : q ∈ c, ∀ s : I,
      (s : ℝ) ∈ J →
      mu s {y | (⟨s, y⟩ : F.SpaceTime) ∈
        F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) (hbase q hq)} ≤ M) :
    let sliceMass : ℝ → ℝ≥0∞ := fun t => if ht : t ∈ I then
      mu ⟨t, ht⟩ {y | (⟨⟨t, ht⟩, y⟩ : F.SpaceTime) ∈ E} else 0
    let b : ℝ → ℝ≥0∞ := fun t => ∑ q ∈ c,
      (Icc ((q.time : ℝ) - (r : ℝ) ^ 2)
        ((q.time : ℝ) + (r : ℝ) ^ 2)).indicator (fun _ : ℝ => M) t
    Measurable b ∧
      (∀ t, sliceMass t ≤ b t) ∧
      (∀ t, b t ≤ (c.card : ℝ≥0∞) * M) ∧
      (∫⁻ t, b t) = (c.card : ℝ≥0∞) *
        (M * ENNReal.ofReal (2 * (r : ℝ) ^ 2)) := by
  classical
  intro sliceMass b
  let A (q : c) (s : I) : Set (F.Slice s) :=
    {y | (⟨s, y⟩ : F.SpaceTime) ∈
      F.parabolicNeighborhood q.val r (r ^ 2) (r ^ 2) (hbase q.val q.property)}
  have hmeas (q : F.SpaceTime) : Measurable fun t : ℝ =>
      (Icc ((q.time : ℝ) - (r : ℝ) ^ 2)
        ((q.time : ℝ) + (r : ℝ) ^ 2)).indicator (fun _ : ℝ => M) t :=
    measurable_const.indicator measurableSet_Icc
  refine ⟨Finset.measurable_sum c (fun q _ => hmeas q), ?_, ?_, ?_⟩
  · intro t
    by_cases htI : t ∈ I
    · let s : I := ⟨t, htI⟩
      by_cases htJ : t ∈ J
      · have hsection : {y : F.Slice s | (⟨s, y⟩ : F.SpaceTime) ∈ E} ⊆
            ⋃ q : c, A q s := by
          intro y hy
          obtain ⟨q, hq, hyq⟩ := hcover ⟨s, y⟩ hy
          apply mem_iUnion.mpr
          refine ⟨⟨q, hq⟩, ?_⟩
          change (⟨s, y⟩ : F.SpaceTime) ∈
            F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) (hbase q hq)
          simpa only [Subsingleton.elim _ _] using hyq
        calc
          sliceMass t = mu s {y | (⟨s, y⟩ : F.SpaceTime) ∈ E} := by
            simp only [sliceMass, dite_eq_left htI]
            rfl
          _ ≤ mu s (⋃ q : c, A q s) := measure_mono hsection
          _ ≤ ∑ q : c, mu s (A q s) :=
            measure_iUnion_fintype_le (mu s) fun q => A q s
          _ ≤ ∑ q : c,
              (Icc ((q.val.time : ℝ) - (r : ℝ) ^ 2)
                ((q.val.time : ℝ) + (r : ℝ) ^ 2)).indicator (fun _ : ℝ => M) t := by
            apply Finset.sum_le_sum
            intro q _hq
            by_cases htq : t ∈ Icc ((q.val.time : ℝ) - (r : ℝ) ^ 2)
                ((q.val.time : ℝ) + (r : ℝ) ^ 2)
            · simpa only [Set.indicator_of_mem htq] using hmass q.val q.property s htJ
            · have hAempty : A q s = ∅ := by
                ext y
                constructor
                · intro hy
                  exfalso
                  apply htq
                  exact ⟨hy.1, hy.2.1⟩
                · simp
              simp only [hAempty, measure_empty, Set.indicator_of_notMem htq]
              exact le_rfl
          _ = b t := by
            change (∑ q : c,
              (Icc ((q.val.time : ℝ) - (r : ℝ) ^ 2)
                ((q.val.time : ℝ) + (r : ℝ) ^ 2)).indicator (fun _ : ℝ => M) t) =
              ∑ q ∈ c, (Icc ((q.time : ℝ) - (r : ℝ) ^ 2)
                ((q.time : ℝ) + (r : ℝ) ^ 2)).indicator (fun _ : ℝ => M) t
            exact Finset.sum_coe_sort c fun q =>
              (Icc ((q.time : ℝ) - (r : ℝ) ^ 2)
                ((q.time : ℝ) + (r : ℝ) ^ 2)).indicator (fun _ : ℝ => M) t
      · have hsection_empty : {y : F.Slice s | (⟨s, y⟩ : F.SpaceTime) ∈ E} = ∅ := by
          ext y
          constructor
          · intro hy
            exact (htJ (hEtime ⟨s, y⟩ hy)).elim
          · simp
        calc
          sliceMass t = mu s {y | (⟨s, y⟩ : F.SpaceTime) ∈ E} := by
            simp only [sliceMass, dite_eq_left htI]
            rfl
          _ = 0 := by rw [hsection_empty, measure_empty]
          _ ≤ b t := bot_le
    · rw [show sliceMass t = 0 by simp only [sliceMass, dite_eq_right htI]]
      exact bot_le
  · intro t
    calc
      b t ≤ ∑ _q ∈ c, M := by
        apply Finset.sum_le_sum
        intro q hq
        by_cases htq : t ∈ Icc ((q.time : ℝ) - (r : ℝ) ^ 2)
            ((q.time : ℝ) + (r : ℝ) ^ 2) <;> simp [htq]
      _ = (c.card : ℝ≥0∞) * M := by simp [Finset.sum_const, nsmul_eq_mul]
  · rw [lintegral_finsetSum c (fun q _ => hmeas q)]
    simp_rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    have hlength (q : F.SpaceTime) :
        (q.time : ℝ) + (r : ℝ) ^ 2 - ((q.time : ℝ) - (r : ℝ) ^ 2) =
          2 * (r : ℝ) ^ 2 := by ring
    simp_rw [hlength]
    simp [Finset.sum_const, nsmul_eq_mul]

/-- Parabolic sublevel covers with spatial mass of order `r^n` imply
almost-everywhere slice nullity if their parabolic codimension is positive.
The centers keep their original localization even when the measured set is
restricted to a smaller time band. -/
theorem radius_zero_local_nullity_of_sublevel_covers
    {Iinf : Set ℝ} (F : MetricFlow.{u} Iinf) (μ : F.ConjugateHeatFlow)
    {n Δ : ℕ} {a u v σ r₀ C₀ η Cmass : ℝ}
    (hTimes : OrdConnected Iinf) (ha : a ∈ Iinf)
    (hσ : 0 < σ) (hr₀ : 0 < r₀) (hC₀ : 0 ≤ C₀)
    (hCmass : 0 < Cmass) (hη : 0 < η) (hηΔ : η < (Δ : ℝ))
    (R : F.SpaceTime → ℝ≥0∞) (U : Set F.SpaceTime)
    (hmass : ∀ q ∈ U, ∀ (s : Iinf), (s : ℝ) ∈ Icc u v →
      ∀ (r : ℝ≥0), (r : ℝ) ^ 2 ≤ σ / 4 →
        ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iinf,
          (μ.probability s : Measure (F.Slice s)) {y |
            (⟨s, y⟩ : F.SpaceTime) ∈
              F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb} ≤
            ENNReal.ofReal (Cmass * (r : ℝ) ^ n))
    (hU : ∀ z ∈ U, a + σ ≤ (z.time : ℝ))
    (hcover : ∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
            ∃ c : Finset F.SpaceTime,
              (c : Set _) ⊆ {z | z ∈ U ∧ R z ≤ (r : ℝ≥0∞)} ∧
              (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
              ∀ z ∈ U, R z ≤ (r : ℝ≥0∞) →
                ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iinf,
                  z ∈ F.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) :
    (∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
            ∀ s : Iinf, (s : ℝ) ∈ Icc u v → (s : ℝ) ∈ G →
              (μ.probability s : Measure (F.Slice s))
                {y | (⟨s, y⟩ : F.SpaceTime) ∈ U ∧
                  R (⟨s, y⟩ : F.SpaceTime) = 0} = 0) ∧
          (η < (Δ : ℝ) - 2 →
            ∀ s : Iinf, (s : ℝ) ∈ Icc u v →
              (μ.probability s : Measure (F.Slice s))
                {y | (⟨s, y⟩ : F.SpaceTime) ∈ U ∧
                  R (⟨s, y⟩ : F.SpaceTime) = 0} = 0) := by
  let cap : ℝ := min r₀ (min (Real.sqrt σ / 2) η)
  have hsqrt : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
  have hcap : 0 < cap := lt_min hr₀ (lt_min (by positivity) hη)
  let rr : ℕ → ℝ := fun j => cap / (j + 1)
  have hrr (j : ℕ) : 0 < rr j := by
    exact div_pos hcap (by positivity)
  let r : ℕ → ℝ≥0 := fun j => ⟨rr j, (hrr j).le⟩
  have hrcoe (j : ℕ) : (r j : ℝ) = rr j := rfl
  have hrrle (j : ℕ) : rr j ≤ cap := by
    exact div_le_self hcap.le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j))
  have hrange (j : ℕ) : (r j : ℝ) ∈ Ioc (0 : ℝ) r₀ := by
    refine ⟨hrr j, (hrrle j).trans (min_le_left _ _)⟩
  have hrcap (j : ℕ) : (r j : ℝ) ^ 2 ≤ σ / 4 := by
    have hle : rr j ≤ Real.sqrt σ / 2 :=
      (hrrle j).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsqrt_sq : (Real.sqrt σ) ^ 2 = σ := (Real.sq_sqrt hσ.le)
    rw [hrcoe]
    nlinarith only [hrr j, hle, hsqrt_sq]
  choose c hc hcard hcov using fun j => hcover (r j) (hrange j)
  let E : Set F.SpaceTime :=
    {z | z ∈ U ∧ R z = 0 ∧ (z.time : ℝ) ∈ Icc u v}
  let sliceMass : ℝ → ℝ≥0∞ := fun t => if ht : t ∈ Iinf then
    (μ.probability ⟨t, ht⟩ : Measure (F.Slice ⟨t, ht⟩))
      {y | (⟨⟨t, ht⟩, y⟩ : F.SpaceTime) ∈ E}
    else 0
  let mass : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (Cmass * (rr j) ^ n)
  let b : ℕ → ℝ → ℝ≥0∞ := fun j t => ∑ q ∈ c j,
    (Icc ((q.time : ℝ) - (r j : ℝ) ^ 2)
      ((q.time : ℝ) + (r j : ℝ) ^ 2)).indicator (fun _ : ℝ => mass j) t
  have hbase (j : ℕ) (q : F.SpaceTime) (hq : q ∈ c j) :
      (q.time : ℝ) - ((r j) ^ 2 : ℝ≥0) ∈ Iinf := by
    have hqU : q ∈ U := (hc j hq).1
    apply hTimes.out ha q.time.2
    constructor
    · have hmargin := hU q hqU
      simp only [NNReal.coe_pow]
      linarith only [hmargin, hrcap j, hσ]
    · exact sub_le_self _ ((r j) ^ 2).coe_nonneg
  have hcoverE (j : ℕ) (z : F.SpaceTime) (hz : z ∈ E) :
      ∃ q, ∃ hq : q ∈ c j,
        z ∈ F.parabolicNeighborhood q (r j) ((r j) ^ 2) ((r j) ^ 2)
          (hbase j q hq) := by
    obtain ⟨q, hq, hb, hzq⟩ := hcov j z hz.1 (by simp [hz.2.1])
    exact ⟨q, hq, by simpa only [Subsingleton.elim hb (hbase j q hq)] using hzq⟩
  have hmass (j : ℕ) (q : F.SpaceTime) (hq : q ∈ c j)
      (s : Iinf) (hs : (s : ℝ) ∈ Icc u v) :
      (μ.probability s : Measure (F.Slice s))
          {y | (⟨s, y⟩ : F.SpaceTime) ∈
            F.parabolicNeighborhood q (r j) ((r j) ^ 2) ((r j) ^ 2)
              (hbase j q hq)} ≤ mass j := by
    obtain ⟨hb, hbound⟩ := hmass q (hc j hq).1 s hs (r j) (hrcap j)
    simpa only [mass, hrcoe, Subsingleton.elim hb (hbase j q hq)] using hbound
  have hmajorant (j : ℕ) :
      Measurable (b j) ∧
        (∀ t, sliceMass t ≤ b j t) ∧
        (∀ t, b j t ≤ (c j).card * mass j) ∧
        (∫⁻ t, b j t) = (c j).card *
          (mass j * ENNReal.ofReal (2 * (r j : ℝ) ^ 2)) := by
    simpa only [sliceMass, b] using
      finite_parabolic_cover_mass_interval_majorant F
        (fun s => μ.probability s) E (Icc u v) (c j) (r j) (mass j)
        (hbase j) (hcoverE j) (fun z hz => hz.2.2) (hmass j)
  have hpowPoint (j : ℕ) :
      C₀ * rr j ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) *
          (Cmass * rr j ^ n) =
        C₀ * Cmass * rr j ^ ((Δ : ℝ) - 2 - η) := by
    have hx := hrr j
    rw [← Real.rpow_natCast (rr j) n]
    calc
      _ = (C₀ * Cmass) *
          (rr j ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) * rr j ^ (n : ℝ)) := by ring
      _ = (C₀ * Cmass) *
          rr j ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η + (n : ℝ)) := by
        rw [Real.rpow_add hx]
      _ = _ := by congr 2; ring
  have hpowIntegral (j : ℕ) :
      C₀ * rr j ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) *
          (Cmass * rr j ^ n) * (2 * rr j ^ 2) =
        2 * C₀ * Cmass * rr j ^ ((Δ : ℝ) - η) := by
    rw [hpowPoint]
    have he : (Δ : ℝ) - η = ((Δ : ℝ) - 2 - η) + 2 := by ring
    rw [he, Real.rpow_add (hrr j), Real.rpow_two]
    ring
  have hcardE (j : ℕ) :
      ((c j).card : ℝ≥0∞) ≤
        ENNReal.ofReal (C₀ * rr j ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η)) := by
    simpa only [hrcoe, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hcard j)
  have hpoint (j : ℕ) (t : ℝ) :
      sliceMass t ≤ ENNReal.ofReal
        (C₀ * Cmass * rr j ^ ((Δ : ℝ) - 2 - η)) := by
    calc
      sliceMass t ≤ b j t := (hmajorant j).2.1 t
      _ ≤ (c j).card * mass j := (hmajorant j).2.2.1 t
      _ ≤ ENNReal.ofReal (C₀ * rr j ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η)) *
          ENNReal.ofReal (Cmass * rr j ^ n) :=
        mul_le_mul_left (hcardE j) _
      _ = ENNReal.ofReal (C₀ * Cmass * rr j ^ ((Δ : ℝ) - 2 - η)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC₀ (Real.rpow_nonneg (hrr j).le _))]
        exact congrArg ENNReal.ofReal (hpowPoint j)
  have hintegral (j : ℕ) :
      (∫⁻ t, b j t) ≤ ENNReal.ofReal
        (2 * C₀ * Cmass * rr j ^ ((Δ : ℝ) - η)) := by
    rw [(hmajorant j).2.2.2]
    calc
      (c j).card * (mass j * ENNReal.ofReal (2 * (r j : ℝ) ^ 2)) ≤
          ENNReal.ofReal (C₀ * rr j ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η)) *
            (ENNReal.ofReal (Cmass * rr j ^ n) * ENNReal.ofReal (2 * rr j ^ 2)) := by
        exact mul_le_mul_left (hcardE j) _
      _ = ENNReal.ofReal (2 * C₀ * Cmass * rr j ^ ((Δ : ℝ) - η)) := by
        rw [← ENNReal.ofReal_mul
          (mul_nonneg hCmass.le (pow_nonneg (hrr j).le n))]
        rw [← ENNReal.ofReal_mul
          (mul_nonneg hC₀ (Real.rpow_nonneg (hrr j).le _))]
        simpa only [mul_assoc] using congrArg ENNReal.ofReal (hpowIntegral j)
  have hrrzero : Tendsto rr atTop (𝓝 0) := by
    simpa only [rr, div_eq_mul_inv, mul_comm, one_mul, mul_zero, zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul cap
  have hintBound : Tendsto
      (fun j => ENNReal.ofReal (2 * C₀ * Cmass * rr j ^ ((Δ : ℝ) - η)))
      atTop (𝓝 0) := by
    have hreal : Tendsto (fun j => 2 * C₀ * Cmass * rr j ^ ((Δ : ℝ) - η))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (hrrzero.rpow_const_nhds_zero (by linarith only [hηΔ])).const_mul
          (2 * C₀ * Cmass)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  have hint : Tendsto (fun j => ∫⁻ t, b j t) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hintBound
      (fun _ => bot_le) hintegral
  obtain ⟨G, hG, hGnull, hGzero⟩ :=
    exists_measurable_conull_zero_set_of_measurable_majorants sliceMass b
      (fun j => (hmajorant j).1) (fun j => (hmajorant j).2.1) hint
  constructor
  · refine ⟨G, hG, hGnull, ?_⟩
    intro s hs hGs
    have hz := hGzero (s : ℝ) hGs
    simpa only [sliceMass, dite_eq_left s.property, E, mem_ofPred_eq, hs, and_true] using hz
  · intro hηpoint s hs
    have hpointPos : 0 < (Δ : ℝ) - 2 - η := by linarith only [hηpoint]
    have hpointBound : Tendsto
        (fun j => ENNReal.ofReal (C₀ * Cmass * rr j ^ ((Δ : ℝ) - 2 - η)))
        atTop (𝓝 0) := by
      have hreal : Tendsto (fun j => C₀ * Cmass * rr j ^ ((Δ : ℝ) - 2 - η))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (hrrzero.rpow_const_nhds_zero hpointPos).const_mul (C₀ * Cmass)
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    have hz : sliceMass (s : ℝ) = 0 :=
      le_antisymm (ge_of_tendsto' hpointBound (fun j => hpoint j (s : ℝ))) bot_le
    simpa only [sliceMass, dite_eq_left s.property, E, mem_ofPred_eq, hs, and_true] using hz

/-- Countably many local slice-nullity statements admit one exceptional set of
times. No measurability of the localized spacetime sets is required. -/
theorem exists_conull_slice_mass_zero_of_countable_cover
    {I : Set ℝ} (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    {ι : Type*} [Countable ι] (E : Set F.SpaceTime) (U : ι → Set F.SpaceTime)
    (hcover : E ⊆ ⋃ i, U i)
    (hlocal : ∀ i, ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
      ∀ t : I, (t : ℝ) ∈ G →
        (μ.probability t : Measure (F.Slice t))
          {y | (⟨t, y⟩ : F.SpaceTime) ∈ E ∩ U i} = 0) :
    ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
      ∀ t : I, (t : ℝ) ∈ G →
        (μ.probability t : Measure (F.Slice t))
          {y | (⟨t, y⟩ : F.SpaceTime) ∈ E} = 0 := by
  classical
  choose G hG hnull hzero using hlocal
  refine ⟨⋂ i, G i, MeasurableSet.iInter hG, ?_, ?_⟩
  · rw [compl_iInter]
    exact measure_iUnion_null hnull
  · intro t ht
    apply measure_mono_null (t := ⋃ i, {y | (⟨t, y⟩ : F.SpaceTime) ∈ E ∩ U i})
    · intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hy)
      exact mem_iUnion.mpr ⟨i, hy, hi⟩
    · exact measure_iUnion_null fun i => hzero i t (mem_iInter.mp ht i)

end RicciFlow.Bamler.Structure
