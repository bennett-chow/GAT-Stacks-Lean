/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ParabolicNullity
import RicciFlow.Bamler.MetricFlow.Support
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IsLUB

/-! # Almost-everywhere past-slice nullity at splitting codimension one

Bamler, *Structure theory of non-collapsed limits of Ricci flows*, §15,
proof of Theorem 15.28(b), uses the lifetimes of the covering parabolic balls
to pass from a covering estimate to a null exceptional slice for almost every
past time. In dimension four the codimension-one estimate gives at most
`A r^(-5-η)` balls. A common later pole gives slice mass at most `B r⁴` per
ball, and each ball has a time window of length `2 r²`.

The infimum of the measurable time envelopes is measurable even when no
joint measurability of exceptional sets in the varying slices is available.
The covering estimate and the common-pole slice estimate are geometric inputs.
-/

open Set Filter MeasureTheory Bamler
open scoped Topology NNReal ENNReal

noncomputable section

namespace BryantBlueprint

private def parabolicTimeWindow (u ρ : ℝ) : Set ℝ := Icc (u - ρ ^ 2) (u + ρ ^ 2)

private theorem lintegral_parabolicTimeWindow (u ρ m : ℝ) (hm : 0 ≤ m) :
    ∫⁻ s : ℝ, (parabolicTimeWindow u ρ).indicator (fun _ => ENNReal.ofReal m) s =
      ENNReal.ofReal (m * (2 * ρ ^ 2)) := by
  rw [parabolicTimeWindow, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    ENNReal.ofReal_mul hm]
  have h : u + ρ ^ 2 - (u - ρ ^ 2) = 2 * ρ ^ 2 := by ring
  rw [h]

/-- Local parabolic covering data for a family of measures in strict past slices.
Both geometric constants are uniform over the time band and the centers. -/
def HasParabolicKernelCoverBounds {I : Set ℝ} (F : MetricFlow I) (t : I)
    (μ : (s : I) → s < t → ProbabilityMeasure (F.Slice s)) (E : Set F.SpaceTime)
    (J : Set ℝ) (η A B : ℝ) (r : ℕ → ℝ≥0) : Prop :=
  ∀ i, ∃ (c : Finset F.SpaceTime)
    (ht : ∀ q : c, ((q.val.time : ℝ) - (r i ^ 2 : ℝ≥0)) ∈ I),
    (c.card : ℝ) ≤ A * (r i : ℝ) ^ (-5 - η) ∧
    (∀ z ∈ E, (z.time : ℝ) ∈ J → z.time < t →
      ∃ q : c, z ∈ F.parabolicBall q.val (r i) (ht q)) ∧
    ∀ (s : I), (s : ℝ) ∈ J → ∀ hst : s < t, ∀ q : c,
      (μ s hst).toMeasure.real
        (parabolicBallSlice F s q.val (r i) (ht q)) ≤ B * (r i : ℝ) ^ 4

/-- Codimension-one parabolic covering bounds imply a null exceptional slice at
almost every earlier time for the measured family. -/
theorem ae_time_measure_null_of_parabolic_covers {I : Set ℝ} (F : MetricFlow I)
    (t : I) (μ : (s : I) → s < t → ProbabilityMeasure (F.Slice s)) (E : Set F.SpaceTime) (J : Set ℝ)
    (η A B : ℝ) (hη : η < 1) (hB : 0 ≤ B)
    (r : ℕ → ℝ≥0) (hrpos : ∀ i, 0 < (r i : ℝ))
    (hr : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 0))
    (hc : HasParabolicKernelCoverBounds F t μ E J η A B r) :
    ∀ᵐ u : ℝ, ∀ hu : u ∈ I, u ∈ J → ∀ hst : (⟨u,hu⟩ : I) < t,
      (μ ⟨u,hu⟩ hst).toMeasure
        {z | (⟨⟨u,hu⟩,z⟩ : F.SpaceTime) ∈ E} = 0 := by
  classical
  unfold HasParabolicKernelCoverBounds at hc
  choose c ht hcard hcover hmass using hc
  let V (i : ℕ) := B * (r i : ℝ) ^ 4
  have hV (i : ℕ) : 0 ≤ V i := mul_nonneg hB (by positivity)
  let w (i : ℕ) (q : c i) := parabolicTimeWindow (q.val.time : ℝ) (r i)
  let e (i : ℕ) (q : c i) := (w i q).indicator (fun _ : ℝ => ENNReal.ofReal (V i))
  let f (i : ℕ) (s : ℝ) := ∑ q : c i, e i q s
  have he (i : ℕ) (q : c i) : Measurable (e i q) :=
    measurable_const.indicator measurableSet_Icc
  have hf (i : ℕ) : Measurable (f i) :=
    Finset.measurable_fun_sum _ fun q _ => he i q
  have hfi (i : ℕ) : ∫⁻ s : ℝ, f i s ≤ ENNReal.ofReal (2 * A * B * (r i : ℝ) ^ (1 - η)) := by
    calc
      ∫⁻ s : ℝ, f i s = ∑ q : c i, ∫⁻ s : ℝ, e i q s :=
        lintegral_finsetSum _ fun q _ => he i q
      _ = ∑ _q : c i, ENNReal.ofReal (V i * (2 * (r i : ℝ) ^ 2)) :=
        Finset.sum_congr rfl fun q _ => lintegral_parabolicTimeWindow _ _ _ (hV i)
      _ = ENNReal.ofReal (((c i).card : ℝ) * (V i * (2 * (r i : ℝ) ^ 2))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (A * (r i : ℝ) ^ (-5 - η)) * (V i * (2 * (r i : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right (hcard i) (mul_nonneg (hV i) (by positivity))
          _ = 2 * A * B * ((r i : ℝ) ^ (-5 - η) * (r i : ℝ) ^ (6 : ℕ)) := by
            dsimp [V]
            ring
          _ = 2 * A * B * (r i : ℝ) ^ (1 - η) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (hrpos i)]
            congr 2
            ring
  have hexp : 0 < 1 - η := sub_pos.mpr hη
  have hpow := ((Real.continuous_rpow_const hexp.le).tendsto 0).comp hr
  have hlim : Tendsto (fun i => ENNReal.ofReal (2 * A * B * (r i : ℝ) ^ (1 - η)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.zero_rpow hexp.ne'] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds (x := 2 * A * B) |>.mul hpow)
  let g (s : ℝ) := ⨅ i, f i s
  have hgi (i : ℕ) : ∫⁻ s : ℝ, g s ≤ ∫⁻ s : ℝ, f i s :=
    lintegral_mono fun s => iInf_le (fun j => f j s) i
  have hg0 : ∫⁻ s : ℝ, g s = 0 :=
    le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun i => (hgi i).trans (hfi i))) bot_le
  filter_upwards [(lintegral_eq_zero_iff (.iInf hf)).mp hg0] with u hu0
  intro hu huJ hst
  let s : I := ⟨u,hu⟩
  let μs := (μ s hst).toMeasure
  let S : Set (F.Slice s) := {z | (⟨s,z⟩ : F.SpaceTime) ∈ E}
  change μs S = 0
  have hbound (i : ℕ) : μs S ≤ f i u := by
    let U (q : c i) := parabolicBallSlice F s q.val (r i) (ht i q)
    have hsub : S ⊆ ⋃ q : c i, U q := by
      intro z hz
      obtain ⟨q,hq⟩ := hcover i ⟨s,z⟩ hz huJ hst
      exact mem_iUnion.mpr ⟨q,hq⟩
    refine ((measure_mono hsub).trans (measure_iUnion_fintype_le μs U)).trans
      (Finset.sum_le_sum fun q _ => ?_)
    by_cases hwin : u ∈ w i q
    · rw [show e i q u = ENNReal.ofReal (V i) from indicator_of_mem hwin _]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μs (U q))]
      exact ENNReal.ofReal_le_ofReal (hmass i s huJ hst q)
    · have hempty : U q = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro z ⟨hl,hu',_⟩
        exact hwin ⟨hl,hu'⟩
      simp [hempty]
  exact le_antisymm ((le_iInf hbound).trans_eq hu0) bot_le

/-- Version with a fixed common later pole. -/
theorem ae_time_kernel_null_of_parabolic_covers {I : Set ℝ} (F : MetricFlow I)
    (t : I) (p : F.Slice t) (E : Set F.SpaceTime) (J : Set ℝ)
    (η A B : ℝ) (hη : η < 1) (hB : 0 ≤ B)
    (r : ℕ → ℝ≥0) (hrpos : ∀ i, 0 < (r i : ℝ))
    (hr : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 0))
    (hc : HasParabolicKernelCoverBounds F t (fun s hs => F.kernelProbability s t hs.le p)
      E J η A B r) :
    ∀ᵐ u : ℝ, ∀ hu : u ∈ I, u ∈ J → ∀ hst : (⟨u,hu⟩ : I) < t,
      (F.kernelProbability ⟨u,hu⟩ t hst.le p).toMeasure
        {z | (⟨⟨u,hu⟩,z⟩ : F.SpaceTime) ∈ E} = 0 :=
  ae_time_measure_null_of_parabolic_covers F t _ E J η A B hη hB r hrpos hr hc

/-- A distinguished conjugate probability in the geometric mass estimate controls
all strictly later poles on the same conull set of times. No uniform quantitative
comparison between the different pole measures is required. -/
theorem ae_time_all_later_kernel_null_of_conjugate_parabolic_covers {I : Set ℝ}
    (F : MetricFlow I) (ν : F.ConjugateHeatFlow) (t : I) (E : Set F.SpaceTime) (J : Set ℝ)
    (η A B : ℝ) (hη : η < 1) (hB : 0 ≤ B)
    (r : ℕ → ℝ≥0) (hrpos : ∀ i, 0 < (r i : ℝ))
    (hr : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 0))
    (hc : HasParabolicKernelCoverBounds F t (fun s _ => ν.probability s) E J η A B r) :
    ∀ᵐ u : ℝ, ∀ hu : u ∈ I, u ∈ J → (⟨u,hu⟩ : I) < t →
      ∀ (v : I) (p : F.Slice v) (hsv : (⟨u,hu⟩ : I) < v),
        (F.kernelProbability ⟨u,hu⟩ v hsv.le p).toMeasure
          {z | (⟨⟨u,hu⟩,z⟩ : F.SpaceTime) ∈ E} = 0 := by
  filter_upwards [ae_time_measure_null_of_parabolic_covers F t _ E J η A B hη hB r hrpos hr hc]
    with u hu
  intro hs hJ hst v p hsv
  let s : I := ⟨u,hs⟩
  have hac : F.kernel s v hsv.le p ≪ (ν.probability s : Measure _) := by
    rw [ν.reproduction s v hsv.le]
    exact Measure.absolutelyContinuous_comp_of_forall_dominating_rows _ _
      (fun y => F.kernel_absolutelyContinuous s v hsv p y)
  exact hac (hu hs hJ hst)

/-- The good earlier times in the Nash-entropy argument (Bamler III, (15.46))
give a strictly decreasing sequence of good radii at *each* actual later pole.
Every complete tested time interval belongs to the original domain. -/
theorem exists_good_kernel_scales_of_ae_time {I : Set ℝ} (F : MetricFlow I)
    (t : I) (p : F.Slice t) (E : Set F.SpaceTime) {a : ℝ} (hat : a < (t : ℝ))
    (hI : Ioo a (t : ℝ) ⊆ I)
    (hnull : ∀ᵐ u : ℝ, ∀ hu : u ∈ Ioo a (t : ℝ),
      (F.kernelProbability ⟨u, hI hu⟩ t hu.2.le p).toMeasure
        {z | (⟨⟨u,hI hu⟩,z⟩ : F.SpaceTime) ∈ E} = 0) :
    ∃ (r : ℕ → ℝ) (s : ℕ → I), StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ j, 0 < r j ∧ (s j : ℝ) = (t : ℝ) - r j ^ 2 ∧ Icc (s j : ℝ) (t : ℝ) ⊆ I ∧
        ∃ hst : s j < t, (F.kernelProbability (s j) t hst.le p).toMeasure
          {z | (⟨s j,z⟩ : F.SpaceTime) ∈ E} = 0 := by
  obtain ⟨u, hu, hgood, hlim⟩ := (volume.dense_of_ae hnull).exists_seq_strictMono_tendsto_of_lt hat
  let r (j : ℕ) := Real.sqrt ((t : ℝ) - u j)
  let s (j : ℕ) : I := ⟨u j, hI (hgood j).1⟩
  have hpos (j : ℕ) : 0 < (t : ℝ) - u j := sub_pos.mpr (hgood j).1.2
  refine ⟨r, s, fun i j hij => Real.sqrt_lt_sqrt (hpos j).le (sub_lt_sub_left (hu hij) _), ?_, ?_⟩
  · simpa [r, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds (x := (t : ℝ)) |>.sub hlim)
  · intro j
    refine ⟨Real.sqrt_pos.mpr (hpos j), ?_, ?_, (hgood j).1.2, (hgood j).2 (hgood j).1⟩
    · simp [s, r, Real.sq_sqrt (hpos j).le]
    · intro v hv
      rcases lt_or_eq_of_le hv.2 with h | heq
      · exact hI ⟨(hgood j).1.1.trans_le hv.1, h⟩
      · exact heq ▸ t.2

end BryantBlueprint
