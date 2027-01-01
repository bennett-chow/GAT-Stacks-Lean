/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StarDimensionMinkowski
import RicciFlow.Bamler.MetricFlow.NaturalTopologyExamples
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! # Examples for the star dimensions; the printed limit `r → ∞` is degenerate

Bamler journal Definitions 3.30 and 3.31. The printed Definition 3.30 takes
`lim inf_{r → ∞}` of the cover infima. Larger `r` admits more covers, so this is the
infimum over all radii. Any set inside one defined ball then has finite printed measure in
every dimension, and printed dimension `0` (`printedStarHausdorffDim_eq_zero_of_subset_starBall`).

In the one-point flow over all real times, the unit time segment `{pt} × [0,1]` lies in
one ball. Its corrected dimensions are both `2`, the parabolic dimension of time
(`unitTimeSegment_starHausdorffDim`, `unitTimeSegment_starMinkowskiDim`). Its printed
dimension is `0` (`unitTimeSegment_printed_vs_corrected`). Finite sets whose points admit
all small balls have both dimensions `0`. A point at a left-isolated time admits no ball and
has dimension `∞` (`singleTime_starHausdorffDim_singleton`).
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set Filter
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-! ### The printed limit `r → ∞` -/

/-- The printed formula of Definition 3.30, with `lim inf_{r → ∞}`. It is recorded only to
show that it is degenerate; `starHausdorffMeasure` is the corrected definition. -/
noncomputable def printedStarHausdorffMeasure (d : ℝ≥0) (S : Set F.SpaceTime) : ℝ≥0∞ :=
  liminf (fun r : ℝ≥0 => F.starHausdorffContent d r S) atTop

/-- The dimension attached to the printed formula. -/
noncomputable def printedStarHausdorffDim (S : Set F.SpaceTime) : ℝ≥0∞ :=
  ⨅ (d : ℝ≥0) (_ : F.printedStarHausdorffMeasure d S < ∞), (d : ℝ≥0∞)

variable {F}

/-- Under the printed formula, a set inside one defined ball has measure at most `R ^ d`
in every dimension `d`. -/
theorem printedStarHausdorffMeasure_le_of_subset_starBall {S : Set F.SpaceTime}
    {x : F.SpaceTime} {R : ℝ≥0} (hR : 0 < R) (hb : (x.time : ℝ) - (R ^ 2 : ℝ≥0) ∈ I)
    (hS : S ⊆ F.starBall x R) (d : ℝ≥0) :
    F.printedStarHausdorffMeasure d S ≤ (R : ℝ≥0∞) ^ (d : ℝ) := by
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop R] with r hr
  exact (measure_mono hS).trans (starHausdorffContent_starBall_le (p := (x, R)) ⟨hR, hr, hb⟩)

/-- Under the printed formula, every set inside one defined ball has dimension zero. -/
theorem printedStarHausdorffDim_eq_zero_of_subset_starBall {S : Set F.SpaceTime}
    {x : F.SpaceTime} {R : ℝ≥0} (hR : 0 < R) (hb : (x.time : ℝ) - (R ^ 2 : ℝ≥0) ∈ I)
    (hS : S ⊆ F.starBall x R) : F.printedStarHausdorffDim S = 0 := by
  have h := printedStarHausdorffMeasure_le_of_subset_starBall hR hb hS 0
  have hfin : F.printedStarHausdorffMeasure 0 S < ∞ := h.trans_lt (by simp)
  exact nonpos_iff_eq_zero.1 ((iInf₂_le (0 : ℝ≥0) hfin).trans_eq (by simp))

/-! ### Finite sets -/

/-- A finite set whose points admit all small P-star balls has star-Minkowski
dimension zero. -/
theorem starMinkowskiDim_eq_zero_of_finite {S : Set F.SpaceTime} (hS : S.Finite)
    (hroom : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    F.starMinkowskiDim S = 0 := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), ∀ x ∈ S, (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I :=
    (eventually_all_finite hS).2 hroom
  set g : ℝ≥0 → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (Real.log (hS.toFinset.card : ℝ) / Real.log (1 / (r : ℝ))) with hg
  have hglim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      (tendsto_div_log_one_div_nhdsGT_zero (Real.log (hS.toFinset.card : ℝ)))
    rwa [ENNReal.ofReal_zero] at h
  have hbound : ∀ T ⊆ S, ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), F.starMinkowskiRatio T r ≤ g r := by
    intro T hT
    filter_upwards [hev, Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 1 from one_pos)] with r hr hr'
    have hN : F.starCoveringNumber S r ≤ hS.toFinset.card :=
      starCoveringNumber_le_card hS.toFinset (fun x hx => hr x (hS.mem_toFinset.1 hx))
        fun x hx => mem_iUnion₂.2 ⟨x, hS.mem_toFinset.2 hx, mem_starBall_self hr'.1 (hr x hx)⟩
    have hNtop : F.starCoveringNumber S r ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hN
    have hL : 0 < Real.log (1 / (r : ℝ)) := by
      apply Real.log_pos
      rw [one_div]
      exact one_lt_inv_iff₀.2 ⟨by exact_mod_cast hr'.1, by exact_mod_cast hr'.2⟩
    refine (starMinkowskiRatio_mono hT hr'.1 hr'.2).trans ?_
    simp only [starMinkowskiRatio, hNtop, ite_false, hg]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ hL.le
    have hnat : (F.starCoveringNumber S r).toNat ≤ hS.toFinset.card := by
      simpa using ENat.toNat_le_toNat hN (ENat.natCast_ne_top _)
    rcases Nat.eq_zero_or_pos (F.starCoveringNumber S r).toNat with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)
  refine nonpos_iff_eq_zero.1 (iSup_le fun x₀ => iSup_le fun A => iSup_le fun Tm =>
    iSup_le fun Tp => iSup_le fun hb => ?_)
  calc
    _ ≤ limsup g (𝓝[>] 0) := limsup_le_limsup (hbound _ inter_subset_left)
    _ = 0 := hglim.limsup_eq

/-- A finite set whose points admit all small P-star balls has star-Hausdorff
dimension zero. -/
theorem starHausdorffDim_eq_zero_of_finite {S : Set F.SpaceTime} (hS : S.Finite)
    (hroom : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I) :
    F.starHausdorffDim S = 0 :=
  nonpos_iff_eq_zero.1 ((starHausdorffDim_le_starMinkowskiDim
    (isStarSigmaBounded_of_countable hS.countable)).trans_eq
      (starMinkowskiDim_eq_zero_of_finite hS hroom))

/-! ### The one-point flow over all real times -/

/-- In the one-point flow over all real times, a positive-radius P-star ball is exactly
the time window `[t - r², t + r²]`. -/
theorem onePoint_mem_starBall_iff (x y : (onePoint (univ : Set ℝ)).SpaceTime) {r : ℝ≥0}
    (hr : 0 < r) :
    y ∈ (onePoint univ).starBall x r ↔
      (x.time : ℝ) - (r : ℝ) ^ 2 ≤ y.time ∧ (y.time : ℝ) ≤ (x.time : ℝ) + (r : ℝ) ^ 2 := by
  constructor
  · intro hy
    exact time_mem_Icc_of_mem_starBall hy
  · rintro ⟨hl, hu⟩
    rw [starBall_eq_parabolicBall (mem_univ _)]
    refine ⟨?_, ?_, ?_⟩
    · change (x.time : ℝ) - (r ^ 2 : ℝ≥0) ≤ y.time
      simpa using hl
    · simpa using hu
    · change wassersteinOnePrimal (Measure.dirac PUnit.unit).toProbabilityMeasure
        (Measure.dirac PUnit.unit).toProbabilityMeasure < (r : ℝ≥0∞)
      rw [wassersteinOnePrimal_self]
      exact_mod_cast hr

/-- The time of the one-point space-time point at a real time. -/
@[simp] theorem onePointSpaceTime_time (t : ℝ) : ((onePointSpaceTime t).time : ℝ) = t := rfl

/-- Every point of the one-point flow over all real times admits every small ball. -/
theorem onePoint_eventually_defined (x : (onePoint (univ : Set ℝ)).SpaceTime) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ≥0), (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (univ : Set ℝ) :=
  Eventually.of_forall fun _ => mem_univ _

/-- A finite set in the one-point flow has star-Hausdorff dimension zero. -/
theorem onePoint_starHausdorffDim_finite {S : Set (onePoint (univ : Set ℝ)).SpaceTime}
    (hS : S.Finite) : (onePoint univ).starHausdorffDim S = 0 :=
  starHausdorffDim_eq_zero_of_finite hS fun x _ => onePoint_eventually_defined x

/-- A finite set in the one-point flow has star-Minkowski dimension zero. -/
theorem onePoint_starMinkowskiDim_finite {S : Set (onePoint (univ : Set ℝ)).SpaceTime}
    (hS : S.Finite) : (onePoint univ).starMinkowskiDim S = 0 :=
  starMinkowskiDim_eq_zero_of_finite hS fun x _ => onePoint_eventually_defined x

/-- The unit time segment `{pt} × [0,1]` of the one-point flow over all real times. -/
def unitTimeSegment : Set (onePoint (univ : Set ℝ)).SpaceTime :=
  {y | (y.time : ℝ) ∈ Icc 0 1}

/-- The time map sends the unit time segment onto `[0,1]`. -/
theorem time_image_unitTimeSegment :
    (fun y : (onePoint (univ : Set ℝ)).SpaceTime => (y.time : ℝ)) '' unitTimeSegment =
      Icc 0 1 := by
  ext τ
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hτ
    exact ⟨onePointSpaceTime τ, hτ, rfl⟩

/-- The unit time segment lies in the unit ball centered at time zero. -/
theorem unitTimeSegment_subset_starBall :
    unitTimeSegment ⊆ (onePoint (univ : Set ℝ)).starBall (onePointSpaceTime 0) 1 := by
  intro y hy
  have hy' : (y.time : ℝ) ∈ Icc 0 1 := hy
  rw [onePoint_mem_starBall_iff _ _ one_pos]
  simp only [onePointSpaceTime_time, NNReal.coe_one, one_pow, zero_sub, zero_add]
  exact ⟨by linarith [hy'.1], hy'.2⟩

/-- The unit time segment lies in one defined parabolic neighbourhood. -/
theorem isStarBounded_unitTimeSegment :
    (onePoint (univ : Set ℝ)).IsStarBounded unitTimeSegment := by
  refine ⟨onePointSpaceTime 0, 1, 1 ^ 2, 1 ^ 2, mem_univ _, ?_⟩
  have h := unitTimeSegment_subset_starBall
  rwa [starBall_eq_parabolicBall (mem_univ _)] at h

/-- `n` balls of any radius `r` with `1 / (2n) ≤ r²`, centered at the times `(2k+1)/(2n)`,
cover the unit time segment. -/
theorem unitTimeSegment_subset_iUnion_starBall {n : ℕ} (hn : 0 < n) {r : ℝ≥0} (hr : 0 < r)
    (hnr : ((2 * n : ℝ))⁻¹ ≤ (r : ℝ) ^ 2) :
    unitTimeSegment ⊆ ⋃ k ∈ Finset.range n, (onePoint (univ : Set ℝ)).starBall
      (onePointSpaceTime ((2 * k + 1) / (2 * n))) r := by
  intro y hy
  have hτ : (y.time : ℝ) ∈ Icc 0 1 := hy
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set τ : ℝ := (y.time : ℝ) with hτdef
  set k : ℕ := min ⌊(n : ℝ) * τ⌋₊ (n - 1) with hkdef
  have hk : k < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn one_pos)
  have hlow : (k : ℝ) ≤ n * τ :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hn'.le hτ.1))
  have hup : (n : ℝ) * τ ≤ k + 1 := by
    rcases le_total ⌊(n : ℝ) * τ⌋₊ (n - 1) with h | h
    · rw [hkdef, min_eq_left h]
      exact (Nat.lt_floor_add_one _).le
    · rw [hkdef, min_eq_right h, Nat.cast_sub hn, Nat.cast_one]
      nlinarith [hτ.2]
  refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, ?_⟩
  rw [onePoint_mem_starBall_iff _ _ hr, onePointSpaceTime_time]
  have e1 : (2 * (k : ℝ) + 1) / (2 * n) - (2 * n : ℝ)⁻¹ = k / n := by
    field_simp
    ring
  have e2 : (2 * (k : ℝ) + 1) / (2 * n) + (2 * n : ℝ)⁻¹ = (k + 1) / n := by
    field_simp
    ring
  have h1 : (k : ℝ) / n ≤ τ := (div_le_iff₀ hn').2 (by linarith)
  have h2 : τ ≤ ((k : ℝ) + 1) / n := (le_div_iff₀ hn').2 (by linarith)
  constructor <;> linarith

/-- Covering-number bound for the unit time segment. -/
theorem unitTimeSegment_starCoveringNumber_le {n : ℕ} (hn : 0 < n) {r : ℝ≥0} (hr : 0 < r)
    (hnr : ((2 * n : ℝ))⁻¹ ≤ (r : ℝ) ^ 2) :
    (onePoint (univ : Set ℝ)).starCoveringNumber unitTimeSegment r ≤ n := by
  classical
  refine (starCoveringNumber_le_card ((Finset.range n).image fun k : ℕ =>
    onePointSpaceTime ((2 * k + 1) / (2 * n))) (fun _ _ => mem_univ _) ?_).trans ?_
  · intro y hy
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 (unitTimeSegment_subset_iUnion_starBall hn hr hnr hy)
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ hk, hyk⟩
  · exact_mod_cast Finset.card_image_le.trans (Finset.card_range n).le

/-- The unit time segment has finite two-dimensional star-Hausdorff measure. -/
theorem unitTimeSegment_starHausdorffMeasure_two_le :
    (onePoint (univ : Set ℝ)).starHausdorffMeasure 2 unitTimeSegment ≤ 1 := by
  rw [starHausdorffMeasure_apply]
  refine iSup₂_le fun δ hδ => ?_
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * (δ : ℝ) ^ 2)⁻¹)
  have hn0' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn0'
  set ρ : ℝ≥0 := NNReal.sqrt ((2 * n : ℝ≥0)⁻¹) with hρ
  have hρsq : ρ ^ 2 = (2 * n : ℝ≥0)⁻¹ := NNReal.sq_sqrt _
  have hρsq' : (ρ : ℝ) ^ 2 = ((2 * n : ℝ))⁻¹ := by
    rw [← NNReal.coe_pow, hρsq]
    push_cast
    rfl
  have hρ0 : 0 < ρ := NNReal.sqrt_pos.2 (by positivity)
  have hρδ : ρ ≤ δ := by
    have hsq : (ρ : ℝ) ^ 2 ≤ (δ : ℝ) ^ 2 := by
      rw [hρsq']
      have h2 : (2 * (δ : ℝ) ^ 2)⁻¹ ≤ (n : ℝ) := hn.le
      rw [inv_le_comm₀ (by positivity) (by positivity)] at h2 ⊢
      calc ((δ : ℝ) ^ 2)⁻¹ = 2 * (2 * (δ : ℝ) ^ 2)⁻¹ := by field_simp
        _ ≤ 2 * n := by linarith
    exact_mod_cast (pow_le_pow_iff_left₀ ρ.coe_nonneg δ.coe_nonneg two_ne_zero).1 hsq
  have hN := unitTimeSegment_starCoveringNumber_le hn0 hρ0 hρsq'.ge
  have hNtop : (onePoint (univ : Set ℝ)).starCoveringNumber unitTimeSegment ρ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hN
  have hnat : ((onePoint (univ : Set ℝ)).starCoveringNumber unitTimeSegment ρ).toNat ≤ n := by
    simpa using ENat.toNat_le_toNat hN (ENat.natCast_ne_top _)
  calc
    _ ≤ (((onePoint (univ : Set ℝ)).starCoveringNumber unitTimeSegment ρ).toNat : ℝ≥0∞) *
        (ρ : ℝ≥0∞) ^ ((2 : ℝ≥0) : ℝ) :=
      starHausdorffContent_le_starCoveringNumber_mul hρ0 hρδ hNtop
    _ ≤ (n : ℝ≥0∞) * (ρ : ℝ≥0∞) ^ ((2 : ℝ≥0) : ℝ) := by gcongr
    _ = (((n : ℝ≥0) * ρ ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_mul, NNReal.coe_ofNat, ENNReal.rpow_two]
      push_cast
      rfl
    _ ≤ 1 := by
      rw [ENNReal.coe_le_one_iff, hρsq]
      have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn0.ne'
      rw [mul_inv, ← mul_assoc, mul_comm (n : ℝ≥0), mul_assoc, mul_inv_cancel₀ hn', mul_one]
      norm_num

/-- Below dimension two the unit time segment has infinite star-Hausdorff measure. -/
theorem unitTimeSegment_starHausdorffMeasure_eq_top {d : ℝ≥0} (hd : d < 2) :
    (onePoint (univ : Set ℝ)).starHausdorffMeasure d unitTimeSegment = ∞ := by
  set τ : (onePoint (univ : Set ℝ)).SpaceTime → ℝ := fun y => (y.time : ℝ) with hτ
  set μ : OuterMeasure (onePoint (univ : Set ℝ)).SpaceTime :=
    OuterMeasure.comap τ (volume : Measure ℝ).toOuterMeasure with hμ
  have hexp : (0 : ℝ) < 2 - d := sub_pos.2 (by exact_mod_cast hd)
  have hμseg : μ unitTimeSegment = 1 := by
    rw [hμ, OuterMeasure.comap_apply, hτ, time_image_unitTimeSegment]
    simp
  have hkey : ∀ δ : ℝ≥0, 0 < δ → (1 : ℝ≥0∞) ≤ 2 * (δ : ℝ≥0∞) ^ ((2 : ℝ) - d) *
      (onePoint (univ : Set ℝ)).starHausdorffContent d δ unitTimeSegment := by
    intro δ hδ
    have hc0 : 2 * (δ : ℝ≥0∞) ^ ((2 : ℝ) - d) ≠ 0 :=
      mul_ne_zero two_ne_zero (ENNReal.rpow_pos (ENNReal.coe_pos.2 hδ) ENNReal.coe_ne_top).ne'
    have hctop : 2 * (δ : ℝ≥0∞) ^ ((2 : ℝ) - d) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ENNReal.rpow_ne_top_of_nonneg hexp.le ENNReal.coe_ne_top)
    have hle : μ ≤ (2 * (δ : ℝ≥0∞) ^ ((2 : ℝ) - d)) •
        (onePoint (univ : Set ℝ)).starHausdorffContent d δ := by
      rw [starHausdorffContent, OuterMeasure.smul_boundedBy hctop, OuterMeasure.le_boundedBy]
      intro U
      simp only [Pi.smul_apply, smul_eq_mul, starBallCost, ENNReal.mul_iInf_of_ne hc0 hctop]
      refine le_iInf fun p => le_iInf fun hp => le_iInf fun hU => ?_
      have hr0 : (p.2 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hp.1.ne'
      calc
        μ U ≤ μ ((onePoint (univ : Set ℝ)).starBall p.1 p.2) := measure_mono hU
        _ ≤ volume (Icc ((p.1.time : ℝ) - (p.2 : ℝ) ^ 2) ((p.1.time : ℝ) + (p.2 : ℝ) ^ 2)) := by
          rw [hμ, OuterMeasure.comap_apply]
          exact measure_mono (image_subset_iff.2 fun y hy => time_mem_Icc_of_mem_starBall hy)
        _ = 2 * (p.2 : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [Real.volume_Icc, show (p.1.time : ℝ) + (p.2 : ℝ) ^ 2 -
            ((p.1.time : ℝ) - (p.2 : ℝ) ^ 2) = 2 * (p.2 : ℝ) ^ 2 by ring,
            ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow p.2.coe_nonneg,
            ENNReal.ofReal_coe_nnreal, ENNReal.rpow_two]
          norm_num
        _ = 2 * ((p.2 : ℝ≥0∞) ^ ((2 : ℝ) - d) * (p.2 : ℝ≥0∞) ^ (d : ℝ)) := by
          rw [← ENNReal.rpow_add _ _ hr0 ENNReal.coe_ne_top, sub_add_cancel]
        _ ≤ 2 * ((δ : ℝ≥0∞) ^ ((2 : ℝ) - d) * (p.2 : ℝ≥0∞) ^ (d : ℝ)) := by
          gcongr
          exact hp.2.1
        _ = _ := (mul_assoc _ _ _).symm
    calc
      (1 : ℝ≥0∞) = μ unitTimeSegment := hμseg.symm
      _ ≤ _ := hle unitTimeSegment
  by_contra hne
  have hlim : Tendsto (fun δ : ℝ≥0 => 2 * (δ : ℝ≥0∞) ^ ((2 : ℝ) - d) *
      (onePoint (univ : Set ℝ)).starHausdorffMeasure d unitTimeSegment) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (tendsto_coe_rpow_nhdsGT_zero hexp)
      (Or.inr ENNReal.ofNat_ne_top) (a := 2)
    simpa using ENNReal.Tendsto.mul_const h (Or.inr hne)
  have h10 : (1 : ℝ≥0∞) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hkey δ hδ).trans
      (mul_le_mul' le_rfl (starHausdorffContent_le_starHausdorffMeasure d hδ _))
  exact one_ne_zero (nonpos_iff_eq_zero.1 h10)

/-- The unit time segment has star-Hausdorff dimension two. -/
theorem unitTimeSegment_starHausdorffDim :
    (onePoint (univ : Set ℝ)).starHausdorffDim unitTimeSegment = 2 := by
  apply le_antisymm
  · have h := starHausdorffDim_le_of_lt_top
      (unitTimeSegment_starHausdorffMeasure_two_le.trans_lt ENNReal.one_lt_top)
    simpa using h
  · refine le_starHausdorffDim fun d hd => unitTimeSegment_starHausdorffMeasure_eq_top ?_
    exact_mod_cast hd

/-- At small radii the unit time segment has ratio at most two. -/
theorem unitTimeSegment_starMinkowskiRatio_le {r : ℝ≥0} (hr0 : 0 < r) (hr : r < 2⁻¹) :
    (onePoint (univ : Set ℝ)).starMinkowskiRatio unitTimeSegment r ≤ 2 := by
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hr' : (r : ℝ) < 2⁻¹ := by exact_mod_cast hr
  have hr1 : (r : ℝ) < 1 := by linarith
  have hsq : (r : ℝ) ^ 2 ≤ 2⁻¹ := by nlinarith
  set n : ℕ := ⌈(2 * (r : ℝ) ^ 2)⁻¹⌉₊ with hn
  have hge : (2 * (r : ℝ) ^ 2)⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
  have hn0' : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hge
  have hn0 : 0 < n := by exact_mod_cast hn0'
  have hnr : ((2 * n : ℝ))⁻¹ ≤ (r : ℝ) ^ 2 := by
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    calc ((r : ℝ) ^ 2)⁻¹ = 2 * (2 * (r : ℝ) ^ 2)⁻¹ := by field_simp
      _ ≤ 2 * n := by linarith
  have hN := unitTimeSegment_starCoveringNumber_le hn0 hr0 hnr
  have hNtop : (onePoint (univ : Set ℝ)).starCoveringNumber unitTimeSegment r ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hN
  have hnat : ((onePoint (univ : Set ℝ)).starCoveringNumber unitTimeSegment r).toNat ≤ n := by
    simpa using ENat.toNat_le_toNat hN (ENat.natCast_ne_top _)
  have hL : 0 < Real.log (1 / (r : ℝ)) := by
    apply Real.log_pos
    rw [one_div]
    exact one_lt_inv_iff₀.2 ⟨hr0', hr1⟩
  have hnle : (n : ℝ) ≤ (1 / (r : ℝ)) ^ 2 := by
    have hlt : (n : ℝ) < (2 * (r : ℝ) ^ 2)⁻¹ + 1 := Nat.ceil_lt_add_one (by positivity)
    have : (2 * (r : ℝ) ^ 2)⁻¹ + 1 ≤ (1 / (r : ℝ)) ^ 2 := by
      rw [div_pow, one_pow, one_div, mul_inv, ← sub_nonneg]
      have hinv : 2 ≤ ((r : ℝ) ^ 2)⁻¹ := by
        rw [le_inv_comm₀ two_pos (by positivity)]
        exact hsq
      linarith
    linarith
  simp only [starMinkowskiRatio, hNtop, ite_false]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hL]
  calc
    Real.log ((onePoint (univ : Set ℝ)).starCoveringNumber unitTimeSegment r).toNat ≤
        Real.log n := by
      rcases Nat.eq_zero_or_pos
          ((onePoint (univ : Set ℝ)).starCoveringNumber unitTimeSegment r).toNat with h0 | hpos
      · rw [h0, Nat.cast_zero, Real.log_zero]
        exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hnat)
    _ ≤ Real.log ((1 / (r : ℝ)) ^ 2) := Real.log_le_log hn0' hnle
    _ = 2 * Real.log (1 / (r : ℝ)) := by rw [Real.log_pow]; norm_num

/-- The unit time segment has star-Minkowski dimension two. -/
theorem unitTimeSegment_starMinkowskiDim :
    (onePoint (univ : Set ℝ)).starMinkowskiDim unitTimeSegment = 2 := by
  apply le_antisymm
  · refine iSup_le fun x₀ => iSup_le fun A => iSup_le fun Tm => iSup_le fun Tp =>
      iSup_le fun hb => limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < 2⁻¹ by norm_num)] with r hr
    have hr1 : r < 1 := hr.2.trans (by norm_num)
    exact (starMinkowskiRatio_mono inter_subset_left hr.1 hr1).trans
      (unitTimeSegment_starMinkowskiRatio_le hr.1 hr.2)
  · rw [← unitTimeSegment_starHausdorffDim]
    exact starHausdorffDim_le_starMinkowskiDim_of_isStarBounded isStarBounded_unitTimeSegment

/-- The printed `r → ∞` formula gives the unit time segment dimension `0`, while the
corrected star-Hausdorff and star-Minkowski dimensions are both `2`. -/
theorem unitTimeSegment_printed_vs_corrected :
    (onePoint (univ : Set ℝ)).printedStarHausdorffDim unitTimeSegment = 0 ∧
      (onePoint (univ : Set ℝ)).starHausdorffDim unitTimeSegment = 2 ∧
      (onePoint (univ : Set ℝ)).starMinkowskiDim unitTimeSegment = 2 :=
  ⟨printedStarHausdorffDim_eq_zero_of_subset_starBall one_pos (mem_univ _)
      unitTimeSegment_subset_starBall,
    unitTimeSegment_starHausdorffDim, unitTimeSegment_starMinkowskiDim⟩

/-! ### A left-isolated time -/

/-- No positive-radius P-star ball is defined in a one-time flow. A point there has infinite
star-Hausdorff measure in every dimension, and dimension `∞`. So the hypothesis `hroom` of
`starHausdorffDim_eq_zero_of_finite` cannot simply be dropped. It is sufficient but not
necessary: the obstruction is a left-isolated time. For example, the initial point of the
one-point flow over `[0, 1]` has no centred ball, but balls centred at later times cover it,
and its dimension is `0`. -/
theorem singleTime_starHausdorffDim_singleton (t : ℝ) (X : Type u) [MetricSpace X]
    [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (x : X) :
    (singleTime t X).starHausdorffDim
      {(⟨⟨t, mem_singleton t⟩, x⟩ : (singleTime t X).SpaceTime)} = ∞ := by
  have hcost : ∀ d δ : ℝ≥0, (singleTime t X).starBallCost d δ = ⊤ := by
    intro d δ
    funext U
    refine iInf_eq_top.2 fun p => iInf_eq_top.2 fun hp => ?_
    exfalso
    have h1 : (p.1.time : ℝ) = t := p.1.time.2
    have h2 : (p.1.time : ℝ) - (p.2 ^ 2 : ℝ≥0) = t := hp.2.2
    have h3 : (0 : ℝ) < (p.2 ^ 2 : ℝ≥0) := by exact_mod_cast pow_pos hp.1 2
    linarith
  refine top_unique (le_starHausdorffDim fun d _ => ?_)
  rw [starHausdorffMeasure_apply]
  refine top_unique (le_iSup₂_of_le 1 one_pos ?_)
  rw [starHausdorffContent, hcost, OuterMeasure.boundedBy_top,
    OuterMeasure.top_apply (singleton_nonempty _)]

end Bamler.MetricFlow
