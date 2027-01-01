/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeTimeEvolutionSpatialApproximation
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Supported scalar Bochner time tests

One native supported countable family supplies compact interior time tests for
primitive-zero pairs in the existing relative H¹-valued L² space. The construction
preserves all fixed-rate weak tests and spatial approximations of the named flow.
Smooth interior derivative density, zero-mean correction and compact primitives
give value and derivative convergence, with their physical gradient pairings.
-/

noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff ENNReal InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private def interiorCutoff (T : ℝ) (hT : 0 < T) (n : ℕ) : ContDiffBump (T / 2) where
  rIn := T / 2 - (T / 4) * (1 / ((n : ℝ) + 1))
  rOut := T / 2 - (T / 8) * (1 / ((n : ℝ) + 1))
  rIn_pos := by
    have hm : 0 < (n : ℝ) + 1 := by positivity
    have hq : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_iff₀ hm).mpr (by nlinarith [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n])
    have h := mul_le_of_le_one_right (show 0 ≤ T / 4 by positivity) hq
    linarith
  rIn_lt_rOut := by
    have h : 0 < (T / 8) * (1 / ((n : ℝ) + 1)) := by positivity
    nlinarith

private lemma interiorCutoff_radius (T : ℝ) (hT : 0 < T) (n : ℕ) :
    (interiorCutoff T hT n).rOut < T / 2 := by
  dsimp only [interiorCutoff]
  have h : 0 < (T / 8) * (1 / ((n : ℝ) + 1)) := by positivity
  linarith

private lemma interiorCutoff_support (T : ℝ) (hT : 0 < T) (n : ℕ) :
    tsupport (interiorCutoff T hT n : ℝ → ℝ) ⊆ Ioo 0 T := by
  rw [(interiorCutoff T hT n).tsupport_eq]
  intro t ht
  have hr := interiorCutoff_radius T hT n
  have hd : |t - T / 2| ≤ (interiorCutoff T hT n).rOut := by
    simpa only [mem_closedBall, Real.dist_eq] using ht
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  constructor <;> linarith

private lemma interiorCutoff_eventually_one (T : ℝ) (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Ioo 0 T) : ∀ᶠ n in atTop, interiorCutoff T hT n t = 1 := by
  have hd : dist t (T / 2) < T / 2 := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hl : Tendsto (fun n : ℕ => (interiorCutoff T hT n).rIn) atTop (𝓝 (T / 2)) := by
    simpa only [interiorCutoff, mul_zero, sub_zero] using
      tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T / 4))
  filter_upwards [hl.eventually (isOpen_Ioi.mem_nhds hd)] with n hn
  exact (interiorCutoff T hT n).one_of_mem_closedBall (le_of_lt hn)

private def meanCorrectionBump (T : ℝ) (hT : 0 < T) : ContDiffBump (T / 2) :=
  ⟨T / 8, T / 4, by positivity, by linarith⟩

private lemma meanCorrectionBump_properties (T : ℝ) (hT : 0 < T) :
    let ρ := (meanCorrectionBump T hT).normed (volume : Measure ℝ)
    ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ioo 0 T ∧
      Integrable ρ ∧ (∫ t, ρ t) = 1 := by
  intro ρ
  refine ⟨(meanCorrectionBump T hT).contDiff_normed,
    (meanCorrectionBump T hT).hasCompactSupport_normed, ?_,
    (meanCorrectionBump T hT).integrable_normed, (meanCorrectionBump T hT).integral_normed⟩
  rw [(meanCorrectionBump T hT).tsupport_normed_eq]
  intro t ht
  have hd : |t - T / 2| ≤ T / 4 := by
    simpa only [mem_closedBall, Real.dist_eq, meanCorrectionBump] using ht
  obtain ⟨hl, hu⟩ := abs_le.mp hd
  constructor <;> linarith

section CutoffLp
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

private lemma cutoff_memLp (T : ℝ) (hT : 0 < T) (n : ℕ)
    (f : Lp B 2 (volume.restrict (Icc 0 T))) :
    MemLp (fun t => interiorCutoff T hT n t • f t) 2 (volume.restrict (Icc 0 T)) := by
  apply (Lp.memLp f).mono
  · exact ((interiorCutoff T hT n).continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f))
  · apply Eventually.of_forall
    intro t
    rw [norm_smul, Real.norm_of_nonneg (interiorCutoff T hT n).nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) (interiorCutoff T hT n).le_one

private lemma cutoff_lp_tendsto (T : ℝ) (hT : 0 < T)
    (f : Lp B 2 (volume.restrict (Icc 0 T))) :
    Tendsto (fun n => (cutoff_memLp T hT n f).toLp
      (fun t => interiorCutoff T hT n t • f t)) atTop (𝓝 f) := by
  let ν := volume.restrict (Icc 0 T)
  let c (n : ℕ) := (cutoff_memLp T hT n f).toLp
    (fun t => interiorCutoff T hT n t • f t)
  have hi : Integrable (fun t => ‖f t‖ ^ 2) ν := (Lp.memLp f).integrable_norm_pow (by decide)
  have he n : AEStronglyMeasurable
      (fun t => ‖interiorCutoff T hT n t • f t - f t‖ ^ 2) ν :=
    (((interiorCutoff T hT n).continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable f)).sub (Lp.aestronglyMeasurable f)).norm.pow 2
  have hb n : ∀ᵐ t ∂ν, ‖‖interiorCutoff T hT n t • f t - f t‖ ^ 2‖ ≤ 4 * ‖f t‖ ^ 2 := by
    apply Eventually.of_forall
    intro t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnorm : ‖interiorCutoff T hT n t • f t‖ ≤ ‖f t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (interiorCutoff T hT n).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (interiorCutoff T hT n).le_one
    have hh := (norm_sub_le (interiorCutoff T hT n t • f t) (f t)).trans
      (add_le_add hnorm le_rfl)
    nlinarith [norm_nonneg (f t), norm_nonneg (interiorCutoff T hT n t • f t - f t)]
  have hinside : ∀ᵐ t ∂ν, t ∈ Ioo 0 T := by
    dsimp only [ν]
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hl : Tendsto (fun n => ∫ t, ‖interiorCutoff T hT n t • f t - f t‖ ^ 2 ∂ν)
      atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ => (0 : ℝ)) (fun t => 4 * ‖f t‖ ^ 2) he (hi.const_mul 4) hb
      (hinside.mono fun t ht => by
        apply tendsto_const_nhds.congr'
        filter_upwards [interiorCutoff_eventually_one T hT ht] with n hn
        simp only [hn, one_smul, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)])
  have hid n : ‖c n - f‖ ^ 2 = ∫ t, ‖interiorCutoff T hT n t • f t - f t‖ ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (c n) f, (cutoff_memLp T hT n f).coeFn_toLp] with t ht hc
    rw [ht]
    dsimp only [Pi.sub_apply]
    rw [hc, real_inner_self_eq_norm_sq]
  have hn : Tendsto (fun n => ‖c n - f‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => ‖c n - f‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hid] using hl
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

private lemma interior_smooth_density (T : ℝ) (hT : 0 < T)
    (f : Lp B 2 (volume.restrict (Icc 0 T))) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → B, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      tsupport g ⊆ Ioo 0 T ∧ ∃ hg : MemLp g 2 (volume.restrict (Icc 0 T)),
        ‖hg.toLp g - f‖ < ε := by
  let ν := volume.restrict (Icc 0 T)
  obtain ⟨g, hgc, hgd, hge⟩ := (Lp.memLp f).exist_eLpNorm_sub_le
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    (show 0 < ε / 2 by positivity)
  have hgm : MemLp g 2 ν := hgd.continuous.memLp_of_hasCompactSupport hgc
  have hdist : dist f (hgm.toLp g) ≤ ε / 2 := by
    rw [Lp.dist_def]
    have heq : eLpNorm ((f : ℝ → B) - ⇑(hgm.toLp g)) 2 ν =
        eLpNorm ((f : ℝ → B) - g) 2 ν := by
      apply eLpNorm_congr_ae
      filter_upwards [hgm.coeFn_toLp] with t ht
      simp only [Pi.sub_apply, ht]
    rw [heq]
    exact (ENNReal.toReal_mono (by finiteness) hge).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (cutoff_lp_tendsto T hT (hgm.toLp g))
    (ε / 2) (by positivity)
  let k := interiorCutoff T hT N
  let h : ℝ → B := fun t => k t • g t
  have hhc : HasCompactSupport h := k.hasCompactSupport.smul_right
  have hhd : ContDiff ℝ ∞ h := k.contDiff.smul hgd
  have hhm : MemLp h 2 ν := hhd.continuous.memLp_of_hasCompactSupport hhc
  have hclass : hhm.toLp h = (cutoff_memLp T hT N (hgm.toLp g)).toLp
      (fun t => k t • (hgm.toLp g) t) := by
    apply Lp.ext
    filter_upwards [hhm.coeFn_toLp, (cutoff_memLp T hT N (hgm.toLp g)).coeFn_toLp,
      hgm.coeFn_toLp] with t ht hk hg
    rw [ht, hk, hg]
  refine ⟨h, hhc, hhd, ?_, hhm, ?_⟩
  · exact (tsupport_smul_subset_left k g).trans (interiorCutoff_support T hT N)
  · rw [← dist_eq_norm]
    have hh : dist (hhm.toLp h) (hgm.toLp g) < ε / 2 := by
      rw [hclass]
      exact hN N le_rfl
    have := dist_triangle (hhm.toLp h) (hgm.toLp g) f
    rw [dist_comm (hgm.toLp g) f] at this
    linarith
end CutoffLp

section IntegralEstimate
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]

private lemma norm_integral_lp_le (f : Lp B 2 ν) :
    ‖∫ t, f t ∂ν‖ ≤ ν.real univ ^ (1 / (2 : ℝ)) * ‖f‖ := by
  let m := ∫ t, f t ∂ν
  have heq : ⟪Lp.const 2 ν m, f⟫_ℝ = ‖m‖ ^ 2 := by
    have h := L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ
      (μ := ν) MeasurableSet.univ (measure_ne_top ν univ) m f
    simp only [indicatorConstLp_univ, Measure.restrict_univ] at h
    exact h.trans (real_inner_self_eq_norm_sq m)
  have hnorm : ‖Lp.const 2 ν m‖ = ‖m‖ * ν.real univ ^ (1 / (2 : ℝ)) := by
    simpa only [ENNReal.toReal_ofNat] using
      Lp.norm_const' (μ := ν) (p := 2) m (by norm_num) (by norm_num)
  have h := real_inner_le_norm (Lp.const 2 ν m) f
  rw [heq, hnorm] at h
  by_cases hm : ‖m‖ = 0
  · change ‖m‖ ≤ _
    rw [hm]
    positivity
  · have hmpos := lt_of_le_of_ne (norm_nonneg m) (Ne.symm hm)
    change ‖m‖ ≤ _
    nlinarith
end IntegralEstimate

section CompactPrimitive
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private lemma compact_primitive (T : ℝ) (hT : 0 < T) (g : ℝ → B)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ Ioo 0 T)
    (hmean : (∫ t, g t) = 0) :
    let A : ℝ → B := fun t => ∫ s in (0 : ℝ)..t, g s
    ContDiff ℝ 1 A ∧ (∀ t, HasDerivAt A (g t) t) ∧ deriv A = g ∧
      HasCompactSupport A ∧ tsupport A ⊆ Ioo 0 T := by
  intro A
  let s := tsupport g ∪ {T / 2}
  have hsc : IsCompact s := hc.union isCompact_singleton
  have hsn : s.Nonempty := ⟨T / 2, Or.inr rfl⟩
  have hsi : s ⊆ Ioo 0 T := by
    intro t ht
    rcases ht with ht | ht
    · exact hs ht
    · have heq : t = T / 2 := ht
      rw [heq]
      constructor <;> linarith
  obtain ⟨l, hl, hmin⟩ := hsc.exists_isMinOn hsn continuous_id.continuousOn
  obtain ⟨r, hr, hmax⟩ := hsc.exists_isMaxOn hsn continuous_id.continuousOn
  let a := l / 2
  let b := (r + T) / 2
  have ha : 0 < a := by dsimp only [a]; linarith [(hsi hl).1]
  have hb : b < T := by dsimp only [b]; linarith [(hsi hr).2]
  have hgs : Function.support g ⊆ Ioo a b := by
    intro t ht
    have ht' : t ∈ s := Or.inl (subset_tsupport g ht)
    have hlt : l ≤ t := hmin ht'
    have htr : t ≤ r := hmax ht'
    dsimp only [a, b]
    constructor <;> linarith [(hsi hl).1, (hsi hr).2]
  have hleft (t : ℝ) (ht : t ≤ a) : A t = 0 := by
    apply intervalIntegral.integral_zero_ae
    apply Eventually.of_forall
    intro x hx
    have hxa : x ≤ a := hx.2.trans (max_le ha.le ht)
    by_contra hne
    exact (not_lt_of_ge hxa) (hgs hne).1
  have hright (t : ℝ) (ht : b ≤ t) : A t = 0 := by
    change (∫ s in (0 : ℝ)..t, g s) = 0
    rw [intervalIntegral.integral_eq_integral_of_support_subset, hmean]
    intro x hx
    exact ⟨ha.trans (hgs hx).1, (hgs hx).2.le.trans ht⟩
  have hsupport : tsupport A ⊆ Icc a b := by
    apply closure_minimal ?_ isClosed_Icc
    intro t ht
    constructor
    · by_contra h
      exact ht (hleft t (le_of_lt (lt_of_not_ge h)))
    · by_contra h
      exact ht (hright t (le_of_lt (lt_of_not_ge h)))
  have hd (t : ℝ) : HasDerivAt A (g t) t :=
    (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hder : deriv A = g := funext fun t => (hd t).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt, ?_⟩,
    hd, hder, ?_, ?_⟩
  · rw [hder]
    exact hg
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      ((subset_tsupport A).trans hsupport)
  · intro t ht
    exact ⟨ha.trans_le (hsupport ht).1, (hsupport ht).2.trans_lt hb⟩
end CompactPrimitive

section MeanZeroDensity
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

private lemma interior_mean_zero_density (T : ℝ) (hT : 0 < T)
    (f : Lp B 2 (volume.restrict (Icc 0 T))) (hf : (∫ t, f t ∂volume.restrict (Icc 0 T)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → B, HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧
      tsupport g ⊆ Ioo 0 T ∧ (∫ t, g t) = 0 ∧
      ∃ hg : MemLp g 2 (volume.restrict (Icc 0 T)), ‖hg.toLp g - f‖ < ε := by
  let ν := volume.restrict (Icc 0 T)
  let ρ := (meanCorrectionBump T hT).normed (volume : Measure ℝ)
  obtain ⟨hρd, hρc, hρs, hρi, hρone⟩ := meanCorrectionBump_properties T hT
  have hρm : MemLp ρ 2 ν := hρd.continuous.memLp_of_hasCompactSupport hρc
  let r := hρm.toLp ρ
  let C := ν.real univ ^ (1 / (2 : ℝ))
  let K := 1 + C * ‖r‖
  have hC : 0 ≤ C := Real.rpow_nonneg (measureReal_nonneg) _
  have hK : 0 < K := by dsimp only [K]; positivity
  obtain ⟨h, hhc, hhd, hhs, hhm, hhe⟩ :=
    interior_smooth_density T hT f (div_pos hε hK)
  let m := ∫ t, h t ∂ν
  let g : ℝ → B := fun t => h t - ρ t • m
  have hgc : HasCompactSupport g := hhc.sub hρc.smul_right
  have hgd : ContDiff ℝ ∞ g := hhd.sub (hρd.smul contDiff_const)
  have hgm : MemLp g 2 ν := hgd.continuous.memLp_of_hasCompactSupport hgc
  have hgs : tsupport g ⊆ Ioo 0 T :=
    (tsupport_sub h (fun t => ρ t • m)).trans
      (union_subset hhs ((tsupport_smul_subset_left ρ (fun _ => m)).trans hρs))
  have hglobal : m = ∫ t, h t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    by_contra hne
    exact ht (Ioo_subset_Icc_self (hhs (subset_tsupport h hne)))
  have hgz : (∫ t, g t) = 0 := by
    rw [integral_sub (hhd.continuous.integrable_of_hasCompactSupport hhc)
      (hρi.smul_const m), integral_smul_const, hρone, one_smul, ← hglobal, sub_self]
  have heq : (∫ t, (hhm.toLp h - f) t ∂ν) = m := by
    calc
      (∫ t, (hhm.toLp h - f) t ∂ν) = ∫ t, (hhm.toLp h) t - f t ∂ν :=
        integral_congr_ae (Lp.coeFn_sub _ _)
      _ = (∫ t, (hhm.toLp h) t ∂ν) - ∫ t, f t ∂ν :=
        integral_sub ((Lp.memLp (hhm.toLp h)).integrable (by norm_num))
          ((Lp.memLp f).integrable (by norm_num))
      _ = m := by rw [integral_congr_ae hhm.coeFn_toLp, hf, sub_zero]
  have hm : ‖m‖ ≤ C * ‖hhm.toLp h - f‖ := by
    simpa only [heq] using norm_integral_lp_le ν (hhm.toLp h - f)
  let L : ℝ →L[ℝ] B := ContinuousLinearMap.toSpanSingleton ℝ m
  have hclass : hgm.toLp g - f = (hhm.toLp h - f) - L.compLp r := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (hgm.toLp g) f, Lp.coeFn_sub (hhm.toLp h) f,
      Lp.coeFn_sub (hhm.toLp h - f) (L.compLp r), hgm.coeFn_toLp, hhm.coeFn_toLp,
      L.coeFn_compLp r, hρm.coeFn_toLp] with t h1 h2 h3 hg hh hL hρ
    rw [h1, h3]
    dsimp only [Pi.sub_apply]
    rw [hg, h2]
    dsimp only [Pi.sub_apply]
    rw [hh, hL, hρ]
    dsimp only [g, L, ContinuousLinearMap.toSpanSingleton_apply]
    abel
  have hLn : ‖L‖ = ‖m‖ := ContinuousLinearMap.norm_toSpanSingleton m
  have hcorr : ‖L.compLp r‖ ≤ C * ‖hhm.toLp h - f‖ * ‖r‖ := by
    exact (L.norm_compLp_le r).trans (by
      rw [hLn]
      exact mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  refine ⟨g, hgc, hgd, hgs, hgz, hgm, ?_⟩
  rw [hclass]
  calc
    ‖hhm.toLp h - f - L.compLp r‖ ≤ ‖hhm.toLp h - f‖ + ‖L.compLp r‖ := norm_sub_le _ _
    _ ≤ ‖hhm.toLp h - f‖ + C * ‖hhm.toLp h - f‖ * ‖r‖ := add_le_add le_rfl hcorr
    _ = K * ‖hhm.toLp h - f‖ := by dsimp only [K]; ring
    _ < ε := by nlinarith [(lt_div_iff₀ hK).mp hhe]
end MeanZeroDensity

section PrimitiveEstimate
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

private lemma norm_primitive_lp_le (T : ℝ) (f : ℝ → B)
    (hf : MemLp f 2 (volume.restrict (Icc 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤
      (volume.restrict (Icc 0 T)).real univ ^ (1 / (2 : ℝ)) * ‖hf.toLp f‖ := by
  let ν := volume.restrict (Icc 0 T)
  let h : ℝ → B := (Ioc 0 t).indicator f
  have hm : MemLp h 2 ν := hf.indicator measurableSet_Ioc
  have hnorm : ‖hm.toLp h‖ ≤ ‖hf.toLp f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hm.coeFn_toLp, hf.coeFn_toLp] with s hh hhf
    rw [hh, hhf]
    exact norm_indicator_le_norm_self f s
  have hint : (∫ s, (hm.toLp h) s ∂ν) = ∫ s in (0 : ℝ)..t, f s := by
    rw [integral_congr_ae hm.coeFn_toLp]
    change (∫ s, (Ioc 0 t).indicator f s ∂volume.restrict (Icc 0 T)) = _
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (show Ioc 0 t ⊆ Icc 0 T from fun s hs =>
        ⟨hs.1.le, hs.2.trans ht.2⟩), intervalIntegral.integral_of_le ht.1]
  rw [← hint]
  exact (norm_integral_lp_le ν (hm.toLp h)).trans
    (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg measureReal_nonneg _))
end PrimitiveEstimate

section PrimitiveApproximation
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

private lemma exists_compact_primitive_approx (T : ℝ) (hT : 0 < T)
    (f : Lp B 2 (volume.restrict (Icc 0 T))) (hf : (∫ t, f t ∂volume.restrict (Icc 0 T)) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ → B, ContDiff ℝ 1 A ∧ HasCompactSupport A ∧ tsupport A ⊆ Ioo 0 T ∧
      (∀ t, A t = ∫ s in (0 : ℝ)..t, deriv A s) ∧
      ∃ hm : MemLp (deriv A) 2 (volume.restrict (Icc 0 T)),
        ‖hm.toLp (deriv A) - f‖ < ε := by
  obtain ⟨g, hgc, hgd, hgs, hgz, hgm, hge⟩ := interior_mean_zero_density T hT f hf hε
  let A : ℝ → B := fun t => ∫ s in (0 : ℝ)..t, g s
  obtain ⟨hA, _, hder, hAc, hAs⟩ := compact_primitive T hT g hgd.continuous hgc hgs hgz
  refine ⟨A, hA, hAc, hAs, ?_, ?_⟩
  · intro t
    rw [hder]
  · change deriv A = g at hder
    rw [hder]
    exact ⟨hgm, hge⟩

omit [CompleteSpace B] in
private lemma primitive_continuous_endpoints (T : NNReal)
    (f : Lp B 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hf : (∫ t, f t ∂volume.restrict (Icc 0 (T : ℝ))) = 0) :
    let U : ℝ → B := fun t => ∫ s in (0 : ℝ)..t, f s
    ContinuousOn U (Icc 0 (T : ℝ)) ∧ U 0 = 0 ∧ U T = 0 := by
  intro U
  have hi : IntegrableOn (f : ℝ → B) (uIcc 0 (T : ℝ)) := by
    rw [uIcc_of_le T.coe_nonneg]
    exact (Lp.memLp f).integrable (by norm_num)
  refine ⟨?_, by simp only [U, intervalIntegral.integral_same], ?_⟩
  · simpa only [uIcc_of_le T.coe_nonneg] using intervalIntegral.continuousOn_primitive_interval hi
  dsimp only [U]
  rw [intervalIntegral.integral_of_le T.coe_nonneg, restrict_Ioc_eq_restrict_Icc, hf]
end PrimitiveApproximation

section PrimitiveConvergence
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

private lemma primitive_convergence (T : NNReal)
    (u du : Lp B 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hu : ∀ᵐ t ∂volume.restrict (Icc 0 (T : ℝ)), u t = ∫ s in (0 : ℝ)..t, du s)
    (b : ℕ → ℝ → B) (hb : ∀ n, ContDiff ℝ 1 (b n) ∧ HasCompactSupport (b n))
    (hp : ∀ n t, b n t = ∫ s in (0 : ℝ)..t, deriv (b n) s)
    (hmd : ∀ n, MemLp (deriv (b n)) 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hdlim : Tendsto (fun n => (hmd n).toLp (deriv (b n))) atTop (𝓝 du)) :
    ∃ hm : ∀ n, MemLp (b n) 2 (volume.restrict (Icc 0 (T : ℝ))),
      Tendsto (fun n => (hm n).toLp (b n)) atTop (𝓝 u) ∧
      TendstoUniformlyOn b (fun t => ∫ s in (0 : ℝ)..t, du s) atTop (Icc 0 (T : ℝ)) := by
  let ν := volume.restrict (Icc 0 (T : ℝ))
  let C := ν.real univ ^ (1 / (2 : ℝ))
  have hC : 0 ≤ C := Real.rpow_nonneg measureReal_nonneg _
  let ad n := (hmd n).toLp (deriv (b n))
  have hbound n t (ht : t ∈ Icc 0 (T : ℝ)) :
      ‖b n t - ∫ s in (0 : ℝ)..t, du s‖ ≤ C * ‖ad n - du‖ := by
    have hd : MemLp (deriv (b n) - ⇑du) 2 ν := (hmd n).sub (Lp.memLp du)
    have hclass : hd.toLp (deriv (b n) - ⇑du) = ad n - du := by
      rw [MemLp.toLp_sub (hmd n) (Lp.memLp du), Lp.toLp_coeFn]
    have hi : IntervalIntegrable (du : ℝ → B) volume 0 t := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      have hdu : IntegrableOn (du : ℝ → B) (Icc 0 (T : ℝ)) :=
        (Lp.memLp du).integrable (by norm_num)
      exact hdu.mono_set
        (show Icc 0 t ⊆ Icc 0 (T : ℝ) from fun s hs => ⟨hs.1, hs.2.trans ht.2⟩)
    rw [hp, ← intervalIntegral.integral_sub
      ((hb n).1.continuous_deriv_one.intervalIntegrable 0 t) hi]
    have hh := norm_primitive_lp_le (T : ℝ) (deriv (b n) - ⇑du) hd ht
    rw [hclass] at hh
    exact hh
  have hnorm : Tendsto (fun n => C * ‖ad n - du‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero] using
      (hdlim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => du) atTop (𝓝 du))).norm.const_mul C
  have hunif : TendstoUniformlyOn b (fun t => ∫ s in (0 : ℝ)..t, du s) atTop (Icc 0 (T : ℝ)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hnorm.eventually (isOpen_Iio.mem_nhds hε)] with n hn t ht
    rw [dist_comm, dist_eq_norm]
    exact (hbound n t ht).trans_lt hn
  have hm n : MemLp (b n) 2 ν :=
    (hb n).1.continuous.memLp_of_hasCompactSupport (hb n).2
  let a n := (hm n).toLp (b n)
  have hnormbound n : ‖a n - u‖ ≤ (C * ‖ad n - du‖) * C := by
    have hle : ‖a n - u‖ ≤ ‖Lp.const 2 ν (C * ‖ad n - du‖)‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (a n) u, (hm n).coeFn_toLp, hu,
        ae_restrict_mem measurableSet_Icc, Lp.coeFn_const (μ := ν) (p := 2) (C * ‖ad n - du‖)]
        with t hsub ha hut ht hc
      rw [hsub]
      dsimp only [Pi.sub_apply]
      rw [ha, hut, hc]
      dsimp only [Function.const_apply]
      rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
      exact hbound n t ht
    refine hle.trans_eq ?_
    rw [Lp.norm_const' (μ := ν) (p := 2) (C * ‖ad n - du‖) (by norm_num) (by norm_num),
      Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    rfl
  have hnorma : Tendsto (fun n => ‖a n - u‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) hnormbound
      (by simpa only [zero_mul] using hnorm.mul_const C)
  exact ⟨hm, tendsto_iff_norm_sub_tendsto_zero.mpr hnorma, hunif⟩
end PrimitiveConvergence

section ProjectionConvergence
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
variable {X : Type*} [MeasurableSpace X]

private lemma projection_lp_tendsto (ν : Measure X) (S : ℕ → B →L[ℝ] B)
    (hS : ∀ n x, ‖S n x‖ ≤ ‖x‖)
    (hlim : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 x)) (u : Lp B 2 ν) :
    Tendsto (fun n => (S n).compLp u) atTop (𝓝 u) := by
  have hi : Integrable (fun t => ‖u t‖ ^ 2) ν := (Lp.memLp u).integrable_norm_pow (by decide)
  have he n : AEStronglyMeasurable (fun t => ‖S n (u t) - u t‖ ^ 2) ν :=
    (((S n).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)).sub
      (Lp.stronglyMeasurable u)).norm.pow 2 |>.aestronglyMeasurable
  have hb n : ∀ᵐ t ∂ν, ‖‖S n (u t) - u t‖ ^ 2‖ ≤ 4 * ‖u t‖ ^ 2 := by
    apply Eventually.of_forall
    intro t
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := (norm_sub_le (S n (u t)) (u t)).trans (add_le_add (hS n (u t)) le_rfl)
    nlinarith [norm_nonneg (u t), norm_nonneg (S n (u t) - u t)]
  have hl : Tendsto (fun n => ∫ t, ‖S n (u t) - u t‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (f := fun _ => (0 : ℝ)) (fun t => 4 * ‖u t‖ ^ 2) he (hi.const_mul 4) hb
      (Eventually.of_forall fun t => by
        simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
          ((hlim (u t)).sub
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => u t) atTop (𝓝 (u t)))).norm.pow 2)
  have hid n : ‖(S n).compLp u - u‖ ^ 2 = ∫ t, ‖S n (u t) - u t‖ ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((S n).compLp u) u, (S n).coeFn_compLp u] with t ht hs
    rw [ht]
    dsimp only [Pi.sub_apply]
    rw [hs, real_inner_self_eq_norm_sq]
  have hn : Tendsto (fun n => ‖(S n).compLp u - u‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => ‖(S n).compLp u - u‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hid] using hl
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn
end ProjectionConvergence

section ProjectedPrimitives
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

private lemma projected_primitive_derivatives
    (P : ℕ → Submodule ℝ B) [∀ n, CompleteSpace (P n)]
    (proj : ∀ n, B →L[ℝ] P n) (T : ℝ) (hT : 0 < T)
    (du : Lp B 2 (volume.restrict (Icc 0 T)))
    (hmean : (∫ t, du t ∂volume.restrict (Icc 0 T)) = 0)
    (hlim : Tendsto (fun n => ((P n).subtypeL.comp (proj n)).compLp du) atTop (𝓝 du)) :
    ∃ α : ∀ n, ℝ → P n,
      (∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧ tsupport (α n) ⊆ Ioo 0 T ∧
        ∀ t, α n t = ∫ s in (0 : ℝ)..t, deriv (α n) s) ∧
      ∃ hmd : ∀ n, MemLp (fun t => ((deriv (α n) t : P n) : B)) 2
        (volume.restrict (Icc 0 T)),
        Tendsto (fun n => (hmd n).toLp (fun t => ((deriv (α n) t : P n) : B))) atTop (𝓝 du) := by
  let ν := volume.restrict (Icc 0 T)
  let d n := (proj n).compLp du
  have hdmean n : (∫ t, (d n) t ∂ν) = 0 := by
    rw [(proj n).integral_compLp du,
      (proj n).integral_comp_comm ((Lp.memLp du).integrable (by norm_num)), hmean, map_zero]
  have hex n := exists_compact_primitive_approx T hT (d n) (hdmean n)
    (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  choose α hαd hαc hαs hαp hαm hαe using hex
  have hmd n : MemLp (fun t => ((deriv (α n) t : P n) : B)) 2 ν :=
    (P n).subtypeL.comp_memLp' (hαm n)
  let ad n := (hmd n).toLp (fun t => ((deriv (α n) t : P n) : B))
  let e n := (hαm n).toLp (deriv (α n)) - d n
  let S n := (P n).subtypeL.comp (proj n)
  have heq n : ad n - (S n).compLp du = (P n).subtypeL.compLp (e n) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (ad n) ((S n).compLp du), (hmd n).coeFn_toLp,
      (S n).coeFn_compLp du, (P n).subtypeL.coeFn_compLp (e n),
      Lp.coeFn_sub ((hαm n).toLp (deriv (α n))) (d n), (hαm n).coeFn_toLp,
      (proj n).coeFn_compLp du] with t h1 h2 h3 h4 h5 h6 h7
    rw [h1]
    dsimp only [Pi.sub_apply]
    rw [h2, h3, h4, h5]
    dsimp only [Pi.sub_apply]
    rw [h6, h7]
    rfl
  have herr n : ‖ad n - (S n).compLp du‖ ≤ 1 / ((n : ℝ) + 1) := by
    rw [heq]
    calc
      ‖(P n).subtypeL.compLp (e n)‖ ≤ ‖(P n).subtypeL‖ * ‖e n‖ :=
        (P n).subtypeL.norm_compLp_le _
      _ ≤ 1 * ‖e n‖ := mul_le_mul_of_nonneg_right (Submodule.norm_subtypeL_le _) (norm_nonneg _)
      _ = ‖e n‖ := one_mul _
      _ ≤ 1 / ((n : ℝ) + 1) := (hαe n).le
  have hbound n : ‖ad n - du‖ ≤ 1 / ((n : ℝ) + 1) + ‖(S n).compLp du - du‖ := by
    exact (norm_sub_le_norm_sub_add_norm_sub _ ((S n).compLp du) _).trans
      (add_le_add (herr n) le_rfl)
  have hbase : Tendsto (fun n => ‖(S n).compLp du - du‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hnorm : Tendsto (fun n => ‖ad n - du‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) hbound
      (by simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add hbase)
  exact ⟨α, fun n => ⟨hαd n, hαc n, hαs n, hαp n⟩, hmd,
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm⟩
end ProjectedPrimitives

section MappedRegularity
variable {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

private lemma mapped_regularity (A : ℝ → B) (hA : ContDiff ℝ 1 A)
    (hc : HasCompactSupport A) {s : Set ℝ} (hs : tsupport A ⊆ s) (L : B →L[ℝ] C) :
    ContDiff ℝ 1 (L ∘ A) ∧
      (∀ t, HasDerivAt (L ∘ A) (L (deriv A t)) t) ∧
      deriv (L ∘ A) = L ∘ deriv A ∧ HasCompactSupport (L ∘ A) ∧
      tsupport (L ∘ A) ⊆ s ∧ tsupport (L ∘ deriv A) ⊆ s := by
  have hd t : HasDerivAt (L ∘ A) (L (deriv A t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t (((hA.differentiable (by norm_num)) t).hasDerivAt)
  have heq : deriv (L ∘ A) = L ∘ deriv A := funext fun t => (hd t).deriv
  have hs' : tsupport (L ∘ A) ⊆ s := (tsupport_comp_subset L.map_zero A).trans hs
  refine ⟨L.contDiff.comp hA, hd, heq, hc.comp_left L.map_zero, hs', ?_⟩
  rw [← heq]
  exact tsupport_deriv_subset.trans hs'
end MappedRegularity

section AllTimes
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

private lemma projected_primitives_all_times
    (P : ℕ → Submodule ℝ B) [∀ n, CompleteSpace (P n)]
    (proj : ∀ n, B →L[ℝ] P n) (T : NNReal)
    (du : Lp B 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hmean : (∫ t, du t ∂volume.restrict (Icc 0 (T : ℝ))) = 0)
    (hlim : Tendsto (fun n => ((P n).subtypeL.comp (proj n)).compLp du) atTop (𝓝 du)) :
    ∃ α : ∀ n, ℝ → P n,
      (∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧ tsupport (α n) ⊆ Ioo 0 (T : ℝ) ∧
        ∀ t, α n t = ∫ s in (0 : ℝ)..t, deriv (α n) s) ∧
      ∃ hmd : ∀ n, MemLp (fun t => ((deriv (α n) t : P n) : B)) 2
        (volume.restrict (Icc 0 (T : ℝ))),
        Tendsto (fun n => (hmd n).toLp (fun t => ((deriv (α n) t : P n) : B))) atTop (𝓝 du) ∧
        (T = 0 → ∀ n t, α n t = 0) := by
  by_cases hT : T = 0
  · subst T
    have hbot : ae (volume.restrict (Icc (0 : ℝ) ((0 : NNReal) : ℝ))) = ⊥ := by simp
    have hdu : du = 0 := by
      apply Lp.ext
      rw [hbot]
      exact Filter.eventually_bot
    let α : ∀ n, ℝ → P n := fun _ _ => 0
    have hα n : ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧
        tsupport (α n) ⊆ Ioo 0 (0 : ℝ) ∧ ∀ t, α n t = ∫ s in (0 : ℝ)..t, deriv (α n) s := by
      refine ⟨contDiff_const, ?_, ?_, ?_⟩
      · exact HasCompactSupport.intro isCompact_empty (by simp [α])
      · simp [α]
      · simp [α]
    have hmd n : MemLp (fun t => ((deriv (α n) t : P n) : B)) 2
        (volume.restrict (Icc 0 (0 : ℝ))) := by
      simp only [α, deriv_const, Submodule.coe_zero]
      exact MemLp.zero
    refine ⟨α, hα, hmd, ?_, fun _ _ _ => rfl⟩
    have heq n : (hmd n).toLp (fun t => ((deriv (α n) t : P n) : B)) = 0 := by
      apply Lp.ext
      have hbot0 : ae (volume.restrict (Icc (0 : ℝ) (0 : ℝ))) = ⊥ := by simp
      rw [hbot0]
      exact Filter.eventually_bot
    rw [hdu]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => (heq n).symm
  · have hTpos : 0 < (T : ℝ) := lt_of_le_of_ne T.coe_nonneg (by exact_mod_cast Ne.symm hT)
    obtain ⟨α, hα, hmd, hconv⟩ := projected_primitive_derivatives P proj (T : ℝ) hTpos du hmean hlim
    exact ⟨α, hα, hmd, hconv, fun h => (hT h).elim⟩
end AllTimes

section TemporalCore
variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

private lemma temporal_core (P : ℕ → Submodule ℝ B) [∀ n, CompleteSpace (P n)]
    (proj : ∀ n, B →L[ℝ] P n)
    (hS : ∀ n x, ‖((P n).subtypeL.comp (proj n)) x‖ ≤ ‖x‖)
    (hpoint : ∀ x, Tendsto (fun n => ((P n).subtypeL.comp (proj n)) x) atTop (𝓝 x))
    (T : NNReal) (u du : Lp B 2 (volume.restrict (Icc 0 (T : ℝ))))
    (hu : ∀ᵐ t ∂volume.restrict (Icc 0 (T : ℝ)), u t = ∫ s in (0 : ℝ)..t, du s)
    (hmean : (∫ t, du t ∂volume.restrict (Icc 0 (T : ℝ))) = 0) :
    ∃ α : ∀ n, ℝ → P n,
      (∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧ tsupport (α n) ⊆ Ioo 0 (T : ℝ)) ∧
      (let β : ℕ → ℝ → B := fun n t => (α n t : B)
       let βd : ℕ → ℝ → B := fun n t => ((deriv (α n) t : P n) : B)
       ∃ (hm : ∀ n, MemLp (β n) 2 (volume.restrict (Icc 0 (T : ℝ))))
         (hmd : ∀ n, MemLp (βd n) 2 (volume.restrict (Icc 0 (T : ℝ)))),
         Tendsto (fun n => (hm n).toLp (β n)) atTop (𝓝 u) ∧
         Tendsto (fun n => (hmd n).toLp (βd n)) atTop (𝓝 du) ∧
         TendstoUniformlyOn β (fun t => ∫ s in (0 : ℝ)..t, du s) atTop (Icc 0 (T : ℝ)) ∧
         (∀ n, ContDiff ℝ 1 (β n) ∧ (∀ t, HasDerivAt (β n) (βd n t) t) ∧
           deriv (β n) = βd n ∧ HasCompactSupport (β n) ∧
           tsupport (β n) ⊆ Ioo 0 (T : ℝ) ∧ tsupport (βd n) ⊆ Ioo 0 (T : ℝ)) ∧
         (T = 0 → ∀ n t, α n t = 0)) := by
  let ν := volume.restrict (Icc 0 (T : ℝ))
  have hproj := projection_lp_tendsto ν (fun n => (P n).subtypeL.comp (proj n)) hS hpoint du
  obtain ⟨α, hα, hmd, hdlim, hzero⟩ := projected_primitives_all_times P proj T du hmean hproj
  let β : ℕ → ℝ → B := fun n t => (α n t : B)
  let βd : ℕ → ℝ → B := fun n t => ((deriv (α n) t : P n) : B)
  have hβ n := mapped_regularity (α n) (hα n).1 (hα n).2.1 (hα n).2.2.1 (P n).subtypeL
  have hβder n : deriv (β n) = βd n := (hβ n).2.2.1
  have hβm n : MemLp (deriv (β n)) 2 ν := by rw [hβder]; exact hmd n
  have hclass n : (hβm n).toLp (deriv (β n)) = (hmd n).toLp (βd n) := by
    apply Lp.ext
    filter_upwards [(hβm n).coeFn_toLp, (hmd n).coeFn_toLp] with t ht hs
    rw [ht, hs, hβder]
  have hβlim : Tendsto (fun n => (hβm n).toLp (deriv (β n))) atTop (𝓝 du) := by
    simpa only [hclass] using hdlim
  have hβp n t : β n t = ∫ s in (0 : ℝ)..t, deriv (β n) s := by
    rw [hβder]
    change (P n).subtypeL (α n t) = ∫ s in (0 : ℝ)..t, (P n).subtypeL (deriv (α n) s)
    rw [(P n).subtypeL.intervalIntegral_comp_comm
      ((hα n).1.continuous_deriv_one.intervalIntegrable 0 t),
      ← (hα n).2.2.2 t]
  obtain ⟨hm, hlim, hunif⟩ := primitive_convergence T u du hu β
    (fun n => ⟨(hβ n).1, (hβ n).2.2.2.1⟩) hβp hβm hβlim
  refine ⟨α, fun n => ⟨(hα n).1, (hα n).2.1, (hα n).2.2.1⟩, hm, hmd,
    hlim, hdlim, hunif, ?_, hzero⟩
  intro n
  exact ⟨(hβ n).1, (hβ n).2.1, hβder n, (hβ n).2.2.2.1,
    (hβ n).2.2.2.2.1, (hβ n).2.2.2.2.2⟩
end TemporalCore

private lemma interior_endpoints {B : Type*} [Zero B] (T : ℝ) (f : ℝ → B)
    (hs : tsupport f ⊆ Ioo 0 T) : f 0 = 0 ∧ f T = 0 := by
  constructor
  · exact image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl 0) (hs h).1)
  · exact image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl T) (hs h).2)


open Bundle Manifold TopologicalSpace
open scoped Manifold RealInnerProductSpace
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
  DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A predicate on existing Lp pairs: H1 in time with values in native Q,
with zero endpoints encoded by its actual primitive and zero total integral. -/
def ScalarRelativeTimePrimitiveZeroPair
    (g : SmoothRiemannianMetric I M) (D : Set M) (T : NNReal)
    (u v : Lp (scalarRelativeFormDomain g D) 2
      (volume.restrict (Icc (0 : ℝ) (T : ℝ)))) : Prop :=
  (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (T : ℝ)),
    u t = ∫ s in (0 : ℝ)..t, v s) ∧
  (∫ s, v s ∂volume.restrict (Icc (0 : ℝ) (T : ℝ))) = 0

/-- The complete native joint contract, with one family chosen before every time pair
and flow datum. -/
def ScalarRelativeSupportedBochnerTimeTestsJointFullProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ :=
    (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧
      HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P := scalarRelativeCountableSpan g D v hv
  DenseRange a ∧ Dense (⋃ n, (P n : Set Q)) ∧
  (∀ n, FiniteDimensional ℝ (P n)) ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 μ),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), j (b : Q) = (hmem n b).toLp (J n b)) ∧
    (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
    (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
      scalarRelativeTimeCompactSupport v n ⊆ D) ∧
    (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    (
    ∀ (r : ℝ) (hr : 0 < r) (b : Q) (φ : ℝ → Q), ContDiff ℝ 1 φ →
      let B := scalarRelativeBoundedGenerator g D r hr
      let Z : ℝ → Q := fun t => scalarRelativeBoundedEvolution g D r hr t b
      let Zd : ℝ → Q := fun t => -(B (Z t))
      let F : ℝ → Lp ℝ 2 μ := fun t => r • j (Z t)
      let Y : ℝ → Q := fun t => scalarRelativeVariationalSolution g D r hr (F t)
      let p : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (Y t)
      let q : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (φ t)
      let qd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (deriv φ t)
      let w : ℕ → ℝ → M → ℝ := fun n t => J n (p n t)
      let z : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
      let zp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
      let mass : ℝ → ℝ := fun t => ⟪j (Z t), j (φ t)⟫_ℝ
      let test : ℝ → ℝ := fun t => ⟪j (Z t), j (deriv φ t)⟫_ℝ
      let energy : ℝ → ℝ := fun t => scalarMinimalEnergy g (Y t) (φ t)
      let massd : ℝ → ℝ := fun t => test t - energy t
      let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * z n t x ∂μ
      let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * zp n t x ∂μ
      let massdn : ℕ → ℝ → ℝ := fun n t =>
        (∫ x, (j (Zd t)) x * z n t x ∂μ) + testn n t
      let energyn : ℕ → ℝ → ℝ := fun n t =>
        ∫ x, g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x) ∂μ
      let residual : ℕ → ℝ → ℝ := fun n t =>
        massdn n t + energyn n t - testn n t
      Z 0 = b ∧ ContDiff ℝ 1 Z ∧ Continuous Zd ∧
      ContDiff ℝ 1 F ∧ ContDiff ℝ 1 Y ∧
      (∀ t, HasDerivAt Z (Zd t) t ∧ deriv Z t = Zd t) ∧
      (∀ t (c : Q), scalarMinimalEnergy g (Y t) c = -⟪j (Zd t), j c⟫_ℝ) ∧
      (∀ n t, w n t = scalarRelativeTimeStage g D v hv J n Y t ∧
        z n t = scalarRelativeTimeStage g D v hv J n φ t ∧
        zp n t = scalarRelativeTimeStageDerivative g D v hv J n φ t) ∧
      (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
        ContDiff ℝ 1 (fun t => z n t x) ∧ Continuous (fun t => zp n t x)) ∧
      (∀ n x t, HasDerivAt (fun s => z n s x) (zp n t x) t) ∧
      (∀ n t,
        Integrable (fun x => (j (Z t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Zd t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Z t)) x * zp n t x) μ ∧
        Integrable (fun x =>
          g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x)) μ) ∧
      (∀ n t,
        massn n t = ⟪j (Z t), j (q n t : Q)⟫_ℝ ∧
        testn n t = ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        massdn n t = ⟪j (Zd t), j (q n t : Q)⟫_ℝ +
          ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        energyn n t = scalarMinimalEnergy g (p n t : Q) (q n t : Q)) ∧
      (∀ n t, massdn n t + scalarMinimalEnergy g (Y t) (q n t : Q) -
        testn n t = 0) ∧
      ContDiff ℝ 1 mass ∧ Continuous massd ∧
      Continuous energy ∧ Continuous test ∧
      (∀ t, HasDerivAt mass (massd t) t) ∧
      (∀ n, ContDiff ℝ 1 (massn n) ∧ Continuous (massdn n) ∧
        Continuous (energyn n) ∧ Continuous (testn n) ∧ Continuous (residual n)) ∧
      (∀ n t, HasDerivAt (massn n) (massdn n t) t) ∧
      (∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn massn mass atTop T ∧
        TendstoUniformlyOn massdn massd atTop T ∧
        TendstoUniformlyOn energyn energy atTop T ∧
        TendstoUniformlyOn testn test atTop T ∧
        TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T) ∧
      (∀ n x, tsupport (fun t => z n t x) ⊆ tsupport φ ∧
        tsupport (fun t => zp n t x) ⊆ tsupport φ) ∧
      ∀ s t : ℝ,
        IntervalIntegrable mass volume s t ∧
        IntervalIntegrable massd volume s t ∧
        IntervalIntegrable energy volume s t ∧
        IntervalIntegrable test volume s t ∧
        (∀ n,
          IntervalIntegrable (massn n) volume s t ∧
          IntervalIntegrable (massdn n) volume s t ∧
          IntervalIntegrable (energyn n) volume s t ∧
          IntervalIntegrable (testn n) volume s t ∧
          IntervalIntegrable (residual n) volume s t ∧
          IntegrableOn (fun τ => |residual n τ|) (Icc s t) (volume : Measure ℝ)) ∧
        (∀ n, (∫ τ in s..t, massdn n τ) = massn n t - massn n s) ∧
        ((∫ τ in s..t, massd τ) = mass t - mass s) ∧
        (mass t - mass s + (∫ τ in s..t, energy τ) -
          (∫ τ in s..t, test τ) = 0) ∧
        (∀ n, (∫ τ in s..t, residual n τ) = massn n t - massn n s +
          (∫ τ in s..t, energyn n τ) - (∫ τ in s..t, testn n τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massn n τ) atTop
          (𝓝 (∫ τ in s..t, mass τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massdn n τ) atTop
          (𝓝 (∫ τ in s..t, massd τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, energyn n τ) atTop
          (𝓝 (∫ τ in s..t, energy τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, testn n τ) atTop
          (𝓝 (∫ τ in s..t, test τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, residual n τ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ τ in Icc s t, |residual n τ| ∂(volume : Measure ℝ))
          atTop (𝓝 0) ∧
        (tsupport φ ⊆ Ioo s t →
          mass s = 0 ∧ mass t = 0 ∧
          (∫ τ in s..t, energy τ) = (∫ τ in s..t, test τ) ∧
          (∀ n, massn n s = 0 ∧ massn n t = 0) ∧
          Tendsto (fun n => (∫ τ in s..t, energyn n τ) -
            (∫ τ in s..t, testn n τ)) atTop (𝓝 0))
    ) ∧
    (let K := scalarRelativeL2Domain g D
     let F := scalarRelativeToL2 g D
     let Z := scalarRelativeL2Evolution g D
     ∀ (T : NNReal) (f : K),
       let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
       let u : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
       let proj : ∀ n, Q →L[ℝ] P n := fun n =>
         scalarRelativeCountableProjection g D v hv n
       let S : ℕ → Q →L[ℝ] Q := fun n => (P n).subtypeL.comp (proj n)
       let c : ∀ n, Lp (P n) 2 ν := fun n => (proj n).compLp u
       let un : ℕ → Lp Q 2 ν := fun n => (S n).compLp u
       let q : ∀ n, ℝ → P n := fun n s => proj n (u s)
       let w : ℕ → ℝ → M → ℝ := fun n s => J n (q n s)
       let massn : ℕ → ℝ → ℝ := fun n s => ∫ x, (w n s x) ^ 2 ∂μ
       let energyn : ℕ → ℝ → ℝ := fun n s =>
         ∫ x, g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x) ∂μ
       (∀ᵐ s ∂ν, F (u s) = Z (Real.toNNReal s) f) ∧
       (∀ n, StronglyMeasurable (q n) ∧ MemLp (q n) 2 ν ∧
         (∀ x, StronglyMeasurable (fun s => w n s x))) ∧
       (∀ n, ∀ᵐ s ∂ν, c n s = q n s ∧ un n s = (q n s : Q)) ∧
       (∀ n s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n s) ∧
         HasCompactSupport (w n s) ∧
         tsupport (w n s) ⊆ scalarRelativeTimeCompactSupport v n ∧
         tsupport (w n s) ⊆ D ∧
         MemLp (w n s) 2 μ ∧
         Integrable (fun x => (w n s x) ^ 2) μ ∧
         Integrable (fun x =>
           g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x)) μ) ∧
       (∀ n s, scalarRelativeCompactLift g D (w n s)
         (hJ n (q n s)).1 (hJ n (q n s)).2.1 (hJ n (q n s)).2.2 = (q n s : Q)) ∧
       (∀ n s, j (q n s : Q) = (hmem n (q n s)).toLp (w n s)) ∧
       (∀ n s, massn n s = ‖j (q n s : Q)‖ ^ 2 ∧
         energyn n s = scalarMinimalEnergy g (q n s : Q) (q n s : Q) ∧
         massn n s + energyn n s = ‖(q n s : Q)‖ ^ 2 ∧
         0 ≤ massn n s ∧ 0 ≤ energyn n s) ∧
       (∀ n, Integrable (massn n) ν ∧ Integrable (energyn n) ν ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) = ‖un n‖ ^ 2 ∧
         ‖un n‖ ≤ ‖u‖ ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) ≤
           ((T : ℝ) + 1 / 2) * ‖f‖ ^ 2) ∧
       Tendsto un atTop (𝓝 u) ∧
       Tendsto (fun n => j.compLp (un n)) atTop (𝓝 (j.compLp u)) ∧
       Tendsto (fun n => F.compLp (un n)) atTop (𝓝 (F.compLp u)) ∧
       Tendsto (fun n => ∫ s, ‖(q n s : Q) - u s‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
       Integrable (fun s => ‖Z (Real.toNNReal s) f‖ ^ 2) ν ∧
       Integrable (fun s => scalarMinimalEnergy g (u s) (u s)) ν ∧
       Tendsto (fun n => ∫ s, massn n s ∂ν) atTop
         (𝓝 (∫ s, ‖Z (Real.toNNReal s) f‖ ^ 2 ∂ν)) ∧
       Tendsto (fun n => ∫ s, energyn n s ∂ν) atTop
         (𝓝 (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν)) ∧
       (‖Z T f‖ ^ 2 + 2 * (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν) = ‖f‖ ^ 2) ∧
       (∀ b : Q, F b = f → ∀ᵐ s ∂ν,
         u s = scalarRelativeEvolution g D (Real.toNNReal s) b) ∧
       (∀ u' : Lp Q 2 ν, (∀ᵐ s ∂ν, F (u' s) = Z (Real.toNNReal s) f) → u' = u) ∧
       (T = 0 → u = 0 ∧ ∀ n, un n = 0 ∧
         (∫ s, massn n s ∂ν) = 0 ∧ (∫ s, energyn n s ∂ν) = 0)
    ) ∧
    (let K := scalarRelativeL2Domain g D
     let F := scalarRelativeToL2 g D
     let Z := scalarRelativeL2Evolution g D
     ∀ (T : NNReal),
       let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
       ∀ (u du : Lp Q 2 ν), ScalarRelativeTimePrimitiveZeroPair g D T u du →
       let U : ℝ → Q := fun t => ∫ s in (0 : ℝ)..t, du s
       ContinuousOn U (Icc (0 : ℝ) (T : ℝ)) ∧ U 0 = 0 ∧ U T = 0 ∧
       ∃ (α : ∀ n, ℝ → P n)
         (_ : ∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧
           tsupport (α n) ⊆ Ioo (0 : ℝ) (T : ℝ)),
         let β : ℕ → ℝ → Q := fun n t => (α n t : Q)
         let βd : ℕ → ℝ → Q := fun n t => ((deriv (α n) t : P n) : Q)
         let w : ℕ → ℝ → M → ℝ := fun n t => J n (α n t)
         let wd : ℕ → ℝ → M → ℝ := fun n t => J n (deriv (α n) t)
         ∃ (hm : ∀ n, MemLp (β n) 2 ν) (hmd : ∀ n, MemLp (βd n) 2 ν),
           let an : ℕ → Lp Q 2 ν := fun n => (hm n).toLp (β n)
           let adn : ℕ → Lp Q 2 ν := fun n => (hmd n).toLp (βd n)
           (∀ t, α 0 t = 0) ∧
           (∀ n, ContDiff ℝ 1 (β n) ∧
             (∀ t, HasDerivAt (β n) (βd n t) t ∧ deriv (β n) t = βd n t) ∧
             β n 0 = 0 ∧ β n T = 0 ∧ βd n 0 = 0 ∧ βd n T = 0 ∧
             HasCompactSupport (β n) ∧ tsupport (β n) ⊆ Ioo (0 : ℝ) (T : ℝ)) ∧
           (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
             (∀ t, HasDerivAt (fun s => w n s x) (wd n t x) t) ∧
             HasCompactSupport (fun t => w n t x) ∧
             tsupport (fun t => w n t x) ⊆ Ioo (0 : ℝ) (T : ℝ) ∧
             tsupport (fun t => wd n t x) ⊆ Ioo (0 : ℝ) (T : ℝ)) ∧
           (∀ n t,
             ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n t) ∧ HasCompactSupport (w n t) ∧
             tsupport (w n t) ⊆ scalarRelativeTimeCompactSupport v n ∧
             ContMDiff I 𝓘(ℝ, ℝ) ∞ (wd n t) ∧ HasCompactSupport (wd n t) ∧
             tsupport (wd n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
           (∀ n t,
             j (β n t) = (hmem n (α n t)).toLp (w n t) ∧
             j (βd n t) = (hmem n (deriv (α n) t)).toLp (wd n t)) ∧
           (∀ n t,
             scalarRelativeCompactLift g D (w n t) (hJ n (α n t)).1
               (hJ n (α n t)).2.1 (hJ n (α n t)).2.2 = β n t ∧
             scalarRelativeCompactLift g D (wd n t) (hJ n (deriv (α n) t)).1
               (hJ n (deriv (α n) t)).2.1 (hJ n (deriv (α n) t)).2.2 = βd n t) ∧
           Tendsto an atTop (𝓝 u) ∧ Tendsto adn atTop (𝓝 du) ∧
           Tendsto (fun n => ‖an n - u‖ + ‖adn n - du‖) atTop (𝓝 0) ∧
           TendstoUniformlyOn β U atTop (Icc (0 : ℝ) (T : ℝ)) ∧
           Tendsto (fun n => j.compLp (an n)) atTop (𝓝 (j.compLp u)) ∧
           Tendsto (fun n => j.compLp (adn n)) atTop (𝓝 (j.compLp du)) ∧
           Tendsto (fun n => ∫ t, ∫ x,
             g.inner x (gradFun g (w n t) x) (gradFun g (w n t) x) ∂μ ∂ν)
             atTop (𝓝 (∫ t, scalarMinimalEnergy g (u t) (u t) ∂ν)) ∧
           (T = 0 → u = 0 ∧ du = 0 ∧ ∀ n t, α n t = 0) ∧
           ∀ f : K,
             let uf : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
             let qf : ∀ n, ℝ → P n := fun n t =>
               scalarRelativeCountableProjection g D v hv n (uf t)
             let wf : ℕ → ℝ → M → ℝ := fun n t => J n (qf n t)
             let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * w n t x ∂μ
             let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * wd n t x ∂μ
             let energyn : ℕ → ℝ → ℝ := fun n t => ∫ x,
               g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x) ∂μ
             (∀ n t, Integrable (fun x => wf n t x * w n t x) μ ∧
               Integrable (fun x => wf n t x * wd n t x) μ ∧
               Integrable (fun x =>
                 g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x)) μ) ∧
             (∀ n t, massn n t = ⟪F (qf n t : Q), F (β n t)⟫_ℝ ∧
               testn n t = ⟪F (qf n t : Q), F (βd n t)⟫_ℝ ∧
               energyn n t = scalarMinimalEnergy g (qf n t : Q) (β n t)) ∧
             (∀ n, Integrable (massn n) ν ∧ Integrable (testn n) ν ∧
               Integrable (energyn n) ν) ∧
             Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ) ν ∧
             Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) ν ∧
             Integrable (fun t => scalarMinimalEnergy g (uf t) (u t)) ν ∧
             Tendsto (fun n => ∫ t, massn n t ∂ν) atTop
               (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ ∂ν)) ∧
             Tendsto (fun n => ∫ t, testn n t ∂ν) atTop
               (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν)) ∧
             Tendsto (fun n => ∫ t, energyn n t ∂ν) atTop
               (𝓝 (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν)))


private lemma family_projection_tendsto
    (g : SmoothRiemannianMetric I M) (D : Set M) (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hd : Dense (⋃ n, (scalarRelativeCountableSpan g D v hv n :
      Set (scalarRelativeFormDomain g D)))) (A : scalarRelativeFormDomain g D) :
    Tendsto (fun n => (scalarRelativeCountableProjection g D v hv n A :
      scalarRelativeFormDomain g D)) atTop (𝓝 A) := by
  let P := scalarRelativeCountableSpan g D v hv
  let : ∀ n, CompleteSpace (P n) := fun n => FiniteDimensional.complete ℝ (P n)
  have hdSup : Dense ((iSup P : Submodule ℝ (scalarRelativeFormDomain g D)) :
      Set (scalarRelativeFormDomain g D)) := by
    apply hd.mono
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact (le_iSup P n) hn
  have htop : ⊤ ≤ (⨆ n, P n).topologicalClosure :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdSup).symm.le
  have hlim := Submodule.starProjection_tendsto_self P hmono A htop
  simpa only [scalarRelativeCountableProjection,
    Submodule.coe_orthogonalProjectionOnto_apply] using hlim

private lemma time_energy_pair (g : SmoothRiemannianMetric I M) (D : Set M)
    (ν : Measure ℝ) (u v : Lp (scalarRelativeFormDomain g D) 2 ν) :
    let j := (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
    Integrable (fun s => scalarMinimalEnergy g (u s) (v s)) ν ∧
      (∫ s, scalarMinimalEnergy g (u s) (v s) ∂ν) =
        ⟪u, v⟫_ℝ - ⟪j.compLp u, j.compLp v⟫_ℝ := by
  intro j
  have h := (L2.integrable_inner (𝕜 := ℝ) u v).sub
    (L2.integrable_inner (𝕜 := ℝ) (j.compLp u) (j.compLp v))
  have hae : (fun s => ⟪u s, v s⟫_ℝ - ⟪(j.compLp u) s, (j.compLp v) s⟫_ℝ) =ᵐ[ν]
      (fun s => scalarMinimalEnergy g (u s) (v s)) := by
    filter_upwards [j.coeFn_compLp u, j.coeFn_compLp v] with s hs ht
    rw [hs, ht]
    rfl
  refine ⟨h.congr hae, ?_⟩
  rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner u v)
    (L2.integrable_inner _ _)]
  exact integral_congr_ae hae.symm

private lemma compact_gradient_pair (g : SmoothRiemannianMetric I M) (f h : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hc : HasCompactSupport f) :
    Integrable (fun x => g.inner x (gradFun g f x) (gradFun g h x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hp : Continuous (fun x => g.inner x (gradFun g f x) (gradFun g h x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨f, hf⟩) (gradG g ⟨h, hh⟩)
  apply hp.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hnot
  have hz : gradFun g f x = 0 := by
    by_contra hne
    exact hnot (support_gradFun_subset g f hne)
  exact hx (by simp only [hz, map_zero, zero_apply])

omit [T2Space M] [SigmaCompactSpace M] in
private lemma scalar_pair (μ : Measure M) (f h : M → ℝ)
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) :
    Integrable (fun x => f x * h x) μ ∧
      (∫ x, f x * h x ∂μ) = ⟪hf.toLp f, hh.toLp h⟫_ℝ := by
  have hae : (fun x => (hf.toLp f) x * (hh.toLp h) x) =ᵐ[μ] (fun x => f x * h x) := by
    filter_upwards [hf.coeFn_toLp, hh.coeFn_toLp] with x hx hy
    rw [hx, hy]
  have hi : Integrable (fun x => (hf.toLp f) x * (hh.toLp h) x) μ := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hh.toLp h)
  refine ⟨hi.congr hae, ?_⟩
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  exact integral_congr_ae hae.symm


private lemma family_physical_pair (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ) ∞ (J n b) ∧ HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hcom : ∀ n (b : scalarRelativeCountableSpan g D v hv n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ : SmoothCcTensorH1 g 0 0) =
        ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b))
    (n : ℕ) (b c : scalarRelativeCountableSpan g D v hv n) :
    let μ := riemannianVolumeMeasure I M g
    let F := scalarRelativeToL2 g D
    Integrable (fun x => J n b x * J n c x) μ ∧
      Integrable (fun x => g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)) μ ∧
      (∫ x, J n b x * J n c x ∂μ) =
        ⟪F (b : scalarRelativeFormDomain g D), F (c : scalarRelativeFormDomain g D)⟫_ℝ ∧
      (∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x) ∂μ) =
        scalarMinimalEnergy g (b : scalarRelativeFormDomain g D)
          (c : scalarRelativeFormDomain g D) := by
  intro μ F
  have hm := scalar_pair μ (J n b) (J n c) (hmem n b) (hmem n c)
  refine ⟨hm.1, compact_gradient_pair g (J n b) (J n c) (hJ n b).1 (hJ n c).1 (hJ n b).2.1,
    ?_, ?_⟩
  · rw [hm.2, ← hclass, ← hclass]
    rfl
  · rw [← hcom n b, ← hcom n c, scalarMinimalEnergy_smoothToTensorH1Compl]
    dsimp only
    rw [SmoothCcTensor.scalar0_ofScalar, SmoothCcTensor.scalar0_ofScalar]


private lemma time_pair_limits (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hpair : ∀ n (b c : scalarRelativeCountableSpan g D v hv n),
      (∫ x, J n b x * J n c x ∂riemannianVolumeMeasure I M g) =
        ⟪scalarRelativeToL2 g D (b : scalarRelativeFormDomain g D),
          scalarRelativeToL2 g D (c : scalarRelativeFormDomain g D)⟫_ℝ ∧
      (∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
        ∂riemannianVolumeMeasure I M g) =
        scalarMinimalEnergy g (b : scalarRelativeFormDomain g D) (c : scalarRelativeFormDomain g D))
    (ν : Measure ℝ)
    (p q : ∀ n, ℝ → scalarRelativeCountableSpan g D v hv n)
    (un vn : ℕ → Lp (scalarRelativeFormDomain g D) 2 ν)
    (hu : ∀ n, ∀ᵐ t ∂ν, un n t = (p n t : scalarRelativeFormDomain g D))
    (hvrep : ∀ n, ∀ᵐ t ∂ν, vn n t = (q n t : scalarRelativeFormDomain g D))
    (u z : Lp (scalarRelativeFormDomain g D) 2 ν)
    (hulim : Tendsto un atTop (𝓝 u)) (hvlim : Tendsto vn atTop (𝓝 z)) :
    let μ := riemannianVolumeMeasure I M g
    let F := scalarRelativeToL2 g D
    let massn := fun n t => ∫ x, J n (p n t) x * J n (q n t) x ∂μ
    let energyn := fun n t => ∫ x,
      g.inner x (gradFun g (J n (p n t)) x) (gradFun g (J n (q n t)) x) ∂μ
    (∀ n, Integrable (massn n) ν ∧ Integrable (energyn n) ν) ∧
      Integrable (fun t => ⟪F (u t), F (z t)⟫_ℝ) ν ∧
      Integrable (fun t => scalarMinimalEnergy g (u t) (z t)) ν ∧
      Tendsto (fun n => ∫ t, massn n t ∂ν) atTop
        (𝓝 (∫ t, ⟪F (u t), F (z t)⟫_ℝ ∂ν)) ∧
      Tendsto (fun n => ∫ t, energyn n t ∂ν) atTop
        (𝓝 (∫ t, scalarMinimalEnergy g (u t) (z t) ∂ν)) := by
  intro μ F massn energyn
  let j := (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  have hMrep n : massn n =ᵐ[ν] fun t => ⟪(F.compLp (un n)) t, (F.compLp (vn n)) t⟫_ℝ := by
    filter_upwards [hu n, hvrep n, F.coeFn_compLp (un n), F.coeFn_compLp (vn n)]
      with t hp hq hF hG
    rw [hF, hG, hp, hq]
    exact (hpair n (p n t) (q n t)).1
  have hErep n : energyn n =ᵐ[ν] fun t => scalarMinimalEnergy g (un n t) (vn n t) := by
    filter_upwards [hu n, hvrep n] with t hp hq
    rw [hp, hq]
    exact (hpair n (p n t) (q n t)).2
  have htarget : (fun t => ⟪(F.compLp u) t, (F.compLp z) t⟫_ℝ) =ᵐ[ν]
      (fun t => ⟪F (u t), F (z t)⟫_ℝ) := by
    filter_upwards [F.coeFn_compLp u, F.coeFn_compLp z] with t ht hs
    rw [ht, hs]
  have hi n : Integrable (massn n) ν ∧ Integrable (energyn n) ν :=
    ⟨(L2.integrable_inner (𝕜 := ℝ) (F.compLp (un n)) (F.compLp (vn n))).congr (hMrep n).symm,
      (time_energy_pair g D ν (un n) (vn n)).1.congr (hErep n).symm⟩
  have hmass n : (∫ t, massn n t ∂ν) = ⟪F.compLp (un n), F.compLp (vn n)⟫_ℝ := by
    rw [integral_congr_ae (hMrep n), L2.inner_def]
  have henergy n : (∫ t, energyn n t ∂ν) =
      ⟪un n, vn n⟫_ℝ - ⟪j.compLp (un n), j.compLp (vn n)⟫_ℝ := by
    rw [integral_congr_ae (hErep n)]
    exact (time_energy_pair g D ν (un n) (vn n)).2
  have hFt : (∫ t, ⟪F (u t), F (z t)⟫_ℝ ∂ν) = ⟪F.compLp u, F.compLp z⟫_ℝ := by
    rw [L2.inner_def]
    exact integral_congr_ae htarget.symm
  have hFu : Tendsto (fun n => F.compLp (un n)) atTop (𝓝 (F.compLp u)) :=
    ((F.compLpL 2 ν).continuous.tendsto u).comp hulim
  have hFv : Tendsto (fun n => F.compLp (vn n)) atTop (𝓝 (F.compLp z)) :=
    ((F.compLpL 2 ν).continuous.tendsto z).comp hvlim
  have hju : Tendsto (fun n => j.compLp (un n)) atTop (𝓝 (j.compLp u)) :=
    ((j.compLpL 2 ν).continuous.tendsto u).comp hulim
  have hjv : Tendsto (fun n => j.compLp (vn n)) atTop (𝓝 (j.compLp z)) :=
    ((j.compLpL 2 ν).continuous.tendsto z).comp hvlim
  refine ⟨hi, (L2.integrable_inner (𝕜 := ℝ) (F.compLp u) (F.compLp z)).congr htarget,
    (time_energy_pair g D ν u z).1, ?_, ?_⟩
  · simp only [hmass, hFt]
    exact hFu.inner hFv
  · rw [(time_energy_pair g D ν u z).2]
    simpa only [henergy] using (hulim.inner hvlim).sub (hju.inner hjv)


private def supportedTimeProperties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ) ∞ (J n b) ∧ HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g)) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  let P := scalarRelativeCountableSpan g D v hv
  (let K := scalarRelativeL2Domain g D
   let F := scalarRelativeToL2 g D
   let Z := scalarRelativeL2Evolution g D
   ∀ (T : NNReal),
     let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
     ∀ (u du : Lp Q 2 ν), ScalarRelativeTimePrimitiveZeroPair g D T u du →
     let U : ℝ → Q := fun t => ∫ s in (0 : ℝ)..t, du s
     ContinuousOn U (Icc (0 : ℝ) (T : ℝ)) ∧ U 0 = 0 ∧ U T = 0 ∧
     ∃ (α : ∀ n, ℝ → P n)
       (_ : ∀ n, ContDiff ℝ 1 (α n) ∧ HasCompactSupport (α n) ∧
         tsupport (α n) ⊆ Ioo (0 : ℝ) (T : ℝ)),
       let β : ℕ → ℝ → Q := fun n t => (α n t : Q)
       let βd : ℕ → ℝ → Q := fun n t => ((deriv (α n) t : P n) : Q)
       let w : ℕ → ℝ → M → ℝ := fun n t => J n (α n t)
       let wd : ℕ → ℝ → M → ℝ := fun n t => J n (deriv (α n) t)
       ∃ (hm : ∀ n, MemLp (β n) 2 ν) (hmd : ∀ n, MemLp (βd n) 2 ν),
         let an : ℕ → Lp Q 2 ν := fun n => (hm n).toLp (β n)
         let adn : ℕ → Lp Q 2 ν := fun n => (hmd n).toLp (βd n)
         (∀ t, α 0 t = 0) ∧
         (∀ n, ContDiff ℝ 1 (β n) ∧
           (∀ t, HasDerivAt (β n) (βd n t) t ∧ deriv (β n) t = βd n t) ∧
           β n 0 = 0 ∧ β n T = 0 ∧ βd n 0 = 0 ∧ βd n T = 0 ∧
           HasCompactSupport (β n) ∧ tsupport (β n) ⊆ Ioo (0 : ℝ) (T : ℝ)) ∧
         (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
           (∀ t, HasDerivAt (fun s => w n s x) (wd n t x) t) ∧
           HasCompactSupport (fun t => w n t x) ∧
           tsupport (fun t => w n t x) ⊆ Ioo (0 : ℝ) (T : ℝ) ∧
           tsupport (fun t => wd n t x) ⊆ Ioo (0 : ℝ) (T : ℝ)) ∧
         (∀ n t,
           ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n t) ∧ HasCompactSupport (w n t) ∧
           tsupport (w n t) ⊆ scalarRelativeTimeCompactSupport v n ∧
           ContMDiff I 𝓘(ℝ, ℝ) ∞ (wd n t) ∧ HasCompactSupport (wd n t) ∧
           tsupport (wd n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
         (∀ n t,
           j (β n t) = (hmem n (α n t)).toLp (w n t) ∧
           j (βd n t) = (hmem n (deriv (α n) t)).toLp (wd n t)) ∧
         (∀ n t,
           scalarRelativeCompactLift g D (w n t) (hJ n (α n t)).1
             (hJ n (α n t)).2.1 (hJ n (α n t)).2.2 = β n t ∧
           scalarRelativeCompactLift g D (wd n t) (hJ n (deriv (α n) t)).1
             (hJ n (deriv (α n) t)).2.1 (hJ n (deriv (α n) t)).2.2 = βd n t) ∧
         Tendsto an atTop (𝓝 u) ∧ Tendsto adn atTop (𝓝 du) ∧
         Tendsto (fun n => ‖an n - u‖ + ‖adn n - du‖) atTop (𝓝 0) ∧
         TendstoUniformlyOn β U atTop (Icc (0 : ℝ) (T : ℝ)) ∧
         Tendsto (fun n => j.compLp (an n)) atTop (𝓝 (j.compLp u)) ∧
         Tendsto (fun n => j.compLp (adn n)) atTop (𝓝 (j.compLp du)) ∧
         Tendsto (fun n => ∫ t, ∫ x,
           g.inner x (gradFun g (w n t) x) (gradFun g (w n t) x) ∂μ ∂ν)
           atTop (𝓝 (∫ t, scalarMinimalEnergy g (u t) (u t) ∂ν)) ∧
         (T = 0 → u = 0 ∧ du = 0 ∧ ∀ n t, α n t = 0) ∧
         ∀ f : K,
           let uf : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
           let qf : ∀ n, ℝ → P n := fun n t =>
             scalarRelativeCountableProjection g D v hv n (uf t)
           let wf : ℕ → ℝ → M → ℝ := fun n t => J n (qf n t)
           let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * w n t x ∂μ
           let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, wf n t x * wd n t x ∂μ
           let energyn : ℕ → ℝ → ℝ := fun n t => ∫ x,
             g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x) ∂μ
           (∀ n t, Integrable (fun x => wf n t x * w n t x) μ ∧
             Integrable (fun x => wf n t x * wd n t x) μ ∧
             Integrable (fun x =>
               g.inner x (gradFun g (wf n t) x) (gradFun g (w n t) x)) μ) ∧
           (∀ n t, massn n t = ⟪F (qf n t : Q), F (β n t)⟫_ℝ ∧
             testn n t = ⟪F (qf n t : Q), F (βd n t)⟫_ℝ ∧
             energyn n t = scalarMinimalEnergy g (qf n t : Q) (β n t)) ∧
           (∀ n, Integrable (massn n) ν ∧ Integrable (testn n) ν ∧
             Integrable (energyn n) ν) ∧
           Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ) ν ∧
           Integrable (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) ν ∧
           Integrable (fun t => scalarMinimalEnergy g (uf t) (u t)) ν ∧
           Tendsto (fun n => ∫ t, massn n t ∂ν) atTop
             (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ ∂ν)) ∧
           Tendsto (fun n => ∫ t, testn n t ∂ν) atTop
             (𝓝 (∫ t, ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ ∂ν)) ∧
           Tendsto (fun n => ∫ t, energyn n t ∂ν) atTop
             (𝓝 (∫ t, scalarMinimalEnergy g (uf t) (u t) ∂ν)))


private lemma supported_time_properties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ) ∞ (J n b) ∧ HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hcom : ∀ n (b : scalarRelativeCountableSpan g D v hv n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ : SmoothCcTensorH1 g 0 0) =
        ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b))
    (hJs : ∀ n b, tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n)
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hd : Dense (⋃ n, (scalarRelativeCountableSpan g D v hv n :
      Set (scalarRelativeFormDomain g D)))) : supportedTimeProperties g D v hv J hJ hmem := by
  intro T ν₀ u du hpair
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let K := scalarRelativeL2Domain g D
  let F := scalarRelativeToL2 g D
  let Z := scalarRelativeL2Evolution g D
  let P := scalarRelativeCountableSpan g D v hv
  let proj := scalarRelativeCountableProjection g D v hv
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  let ν := volume.restrict (Icc (0 : ℝ) (T : ℝ))
  let S n := (P n).subtypeL.comp (proj n)
  let : ∀ n, CompleteSpace (P n) := fun n => FiniteDimensional.complete ℝ (P n)
  have hS n x : ‖S n x‖ ≤ ‖x‖ := by
    exact (P n).norm_orthogonalProjectionOnto_apply_le x
  have hpoint x : Tendsto (fun n => S n x) atTop (𝓝 x) :=
    family_projection_tendsto g D v hv hmono hd x
  obtain ⟨α, hα, hm, hmd, halim, hadlim, huniform, hβ, hzero⟩ :=
    temporal_core P proj hS hpoint T u du hpair.1 hpair.2
  let β : ℕ → ℝ → Q := fun n t => (α n t : Q)
  let βd : ℕ → ℝ → Q := fun n t => ((deriv (α n) t : P n) : Q)
  let an n := (hm n).toLp (β n)
  let adn n := (hmd n).toLp (βd n)
  have hp := family_physical_pair g D v hv J hJ hmem hcom hclass
  have hphysical n b c := And.intro (hp n b c).2.2.1 (hp n b c).2.2.2
  have hdiag := time_pair_limits g D v hv J hphysical ν α α an an
    (fun n => (hm n).coeFn_toLp) (fun n => (hm n).coeFn_toLp) u u halim halim
  have hU := primitive_continuous_endpoints T du hpair.2
  refine ⟨hU.1, hU.2.1, hU.2.2, α, hα, hm, hmd, ?_, ?_, ?_, ?_, ?_, ?_,
    halim, hadlim, ?_, huniform, ?_, ?_, hdiag.2.2.2.2, ?_, ?_⟩
  · intro t
    have hPzero : P 0 = ⊥ := by simp [P, scalarRelativeCountableSpan]
    apply Subtype.ext
    have hz : (α 0 t : Q) ∈ (⊥ : Submodule ℝ Q) := by
      rw [← hPzero]
      exact (α 0 t).property
    simpa only [Submodule.mem_bot, Submodule.coe_zero] using hz
  · intro n
    have he := interior_endpoints (T : ℝ) (β n) (hβ n).2.2.2.2.1
    have hed := interior_endpoints (T : ℝ) (βd n) (hβ n).2.2.2.2.2
    refine ⟨(hβ n).1, ?_, he.1, he.2, hed.1, hed.2,
      (hβ n).2.2.2.1, (hβ n).2.2.2.2.1⟩
    intro t
    exact ⟨(hβ n).2.1 t, congrFun (hβ n).2.2.1 t⟩
  · intro n x
    have hr := mapped_regularity (α n) (hα n).1 (hα n).2.1 (hα n).2.2
      (scalarRelativeTimeEval g D v hv n (J n) x)
    exact ⟨hr.1, hr.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  · intro n t
    exact ⟨(hJ n (α n t)).1, (hJ n (α n t)).2.1, hJs n (α n t),
      (hJ n (deriv (α n) t)).1, (hJ n (deriv (α n) t)).2.1, hJs n (deriv (α n) t)⟩
  · intro n t
    exact ⟨hclass n (α n t), hclass n (deriv (α n) t)⟩
  · intro n t
    constructor <;> apply Subtype.ext
    · exact hcom n (α n t)
    · exact hcom n (deriv (α n) t)
  · have ha := (halim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u))).norm
    have had := (hadlim.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => du) atTop (𝓝 du))).norm
    simpa only [sub_self, norm_zero, add_zero] using ha.add had
  · exact ((j.compLpL 2 ν).continuous.tendsto u).comp halim
  · exact ((j.compLpL 2 ν).continuous.tendsto du).comp hadlim
  · intro hT
    have hbot : ae ν = ⊥ := by simp [ν, hT]
    have hz (x : Lp Q 2 ν) : x = 0 := by
      apply Lp.ext
      rw [hbot]
      exact Filter.eventually_bot
    exact ⟨hz u, hz du, hzero hT⟩
  · intro f
    let uf : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
    let qf : ∀ n, ℝ → P n := fun n t => proj n (uf t)
    let un n := (S n).compLp uf
    have hurep n : ∀ᵐ t ∂ν, un n t = (qf n t : Q) := (S n).coeFn_compLp uf
    have hulim : Tendsto un atTop (𝓝 uf) := projection_lp_tendsto ν S hS hpoint uf
    have hmixed := time_pair_limits g D v hv J hphysical ν qf α un an
      hurep (fun n => (hm n).coeFn_toLp) uf u hulim halim
    have hmixedD := time_pair_limits g D v hv J hphysical ν qf (fun n => deriv (α n)) un adn
      hurep (fun n => (hmd n).coeFn_toLp) uf du hulim hadlim
    have hmassae : (fun t => ⟪F (uf t), F (u t)⟫_ℝ) =ᵐ[ν]
        (fun t => ⟪Z (Real.toNNReal t) f, F (u t)⟫_ℝ) := by
      filter_upwards [scalarRelativeTimeEvolution_realizes g D T f] with t ht
      rw [ht]
    have htestae : (fun t => ⟪F (uf t), F (du t)⟫_ℝ) =ᵐ[ν]
        (fun t => ⟪Z (Real.toNNReal t) f, F (du t)⟫_ℝ) := by
      filter_upwards [scalarRelativeTimeEvolution_realizes g D T f] with t ht
      rw [ht]
    refine ⟨?_, ?_, ?_, hmixed.2.1.congr hmassae, hmixedD.2.1.congr htestae,
      hmixed.2.2.1, ?_, ?_, hmixed.2.2.2.2⟩
    · intro n t
      exact ⟨(hp n (qf n t) (α n t)).1, (hp n (qf n t) (deriv (α n) t)).1,
        (hp n (qf n t) (α n t)).2.1⟩
    · intro n t
      exact ⟨(hp n (qf n t) (α n t)).2.2.1, (hp n (qf n t) (deriv (α n) t)).2.2.1,
        (hp n (qf n t) (α n t)).2.2.2⟩
    · intro n
      exact ⟨(hmixed.1 n).1, (hmixedD.1 n).1, (hmixed.1 n).2⟩
    · rw [← integral_congr_ae hmassae]
      exact hmixed.2.2.2.1
    · rw [← integral_congr_ae htestae]
      exact hmixedD.2.2.2.1


/-- One supported spatial family retains every fixed-rate and flow approximation
and approximates all native H¹-time primitive-zero pairs by compact interior tests. -/
theorem exists_dense_scalarRelativeSupportedBochnerTimeTests
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    ScalarRelativeSupportedBochnerTimeTestsJointFullProp g D := by
  obtain ⟨v, hv, hd, hunion, hfd, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hK0, hK, hJs, hrate, hflow⟩ := exists_dense_scalarRelativeTimeEvolutionSpatialApproximation g D
  refine ⟨v, hv, hd, hunion, hfd, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hK0, hK, hJs, hrate, hflow, ?_⟩
  exact supported_time_properties g D v hv J hJ hmem hcom hclass hJs hmono hunion


end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
