/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Analysis
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Gaussian moment from sublevel moments

Source: `VolumeDichotomy02.tex`, the paragraph integrating `eq:LWmoment` before
`eq:partition`. The proof uses disjoint potential shells and a summable numerical
Gaussian series. Integrability of the Gaussian density is also proved from
the integrable sublevel densities and the same summable shell estimate.
-/

noncomputable section
open Set MeasureTheory Function
namespace RicciFlow.VolumeDichotomy

private theorem gaussian_shell_series_summable :
    Summable (fun n : ℕ => ((n : ℝ) + 2)^2 * Real.exp (-(n : ℝ))) := by
  have h0 := Real.summable_exp_neg_nat
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 (r := 1) zero_lt_one
  have h2 := Real.summable_pow_mul_exp_neg_nat_mul 2 (r := 1) zero_lt_one
  have h := h2.add ((h1.mul_left 4).add (h0.mul_left 4))
  convert h using 1
  ext n
  simp only [neg_mul, one_mul, pow_one]
  ring

variable {X : Type*} [MeasurableSpace X]

/-- A subquadratic sublevel-mass estimate yields the same power of T for the
Gaussian moment. No Gaussian moment bound or volume conclusion is an input. -/
theorem gaussian_moment_of_sublevel_moment (μ : Measure X) (f q : X → ℝ)
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hq0 : ∀ x, 0 ≤ q x)
    {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC : 0 < C)
    (hmoment : ∀ t : ℝ, 0 ≤ t →
      IntegrableOn q {x | f x ≤ t} μ ∧
        (∫ x in {x | f x ≤ t}, q x ∂μ) ≤ C * (1 + t)^(1 + ε)) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 1 ≤ T →
      Integrable (fun x => q x * gaussianWeight f T x) μ ∧
      (∫ x, q x * gaussianWeight f T x ∂μ) ≤ D * T^(1 + ε) := by
  let b : ℕ → ℝ := fun n => ((n : ℝ) + 2)^2 * Real.exp (-(n : ℝ))
  have hb : Summable b := gaussian_shell_series_summable
  have hb0 (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  have hbpos : 0 < ∑' n, b n := by
    have h := hb.le_tsum 0 (fun n _ => hb0 n)
    have hzero : b 0 = 4 := by norm_num [b]
    linarith
  refine ⟨C * ∑' n, b n, mul_pos hC hbpos, ?_⟩
  intro T hT
  have hTpos : 0 < T := by linarith
  have hT0 : 0 ≤ T := hTpos.le
  have hp : 0 ≤ 1 + ε := by linarith
  let s : ℕ → Set X := fun n => {x | (n : ℝ)*T ≤ f x ∧ f x < ((n : ℝ)+1)*T}
  have hs (n : ℕ) : MeasurableSet (s n) :=
    (measurableSet_le measurable_const hf).inter (measurableSet_lt hf measurable_const)
  have hcover : (⋃ n, s n) = univ := by
    apply eq_univ_of_forall
    intro x
    apply mem_iUnion.mpr
    refine ⟨⌊f x / T⌋₊, ?_⟩
    constructor
    · exact (le_div_iff₀ hTpos).mp (Nat.floor_le (div_nonneg (hf0 x) hT0))
    · exact (div_lt_iff₀ hTpos).mp (Nat.lt_floor_add_one (f x / T))
  have hdisj : Pairwise (Disjoint on s) := by
    intro n m hnm
    apply disjoint_left.mpr
    intro x hn hm
    rcases lt_or_gt_of_ne hnm with hnm | hmn
    · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      have hmul := mul_le_mul_of_nonneg_right hcast hT0
      exact (not_lt_of_ge (hm.1.trans' hmul)) hn.2
    · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
      have hmul := mul_le_mul_of_nonneg_right hcast hT0
      exact (not_lt_of_ge (hn.1.trans' hmul)) hm.2
  have hbound (n : ℕ) :
      (∫ x in s n, q x * gaussianWeight f T x ∂μ) ≤ b n * (C * T^(1 + ε)) := by
    have ht : 0 ≤ ((n : ℝ)+1)*T := mul_nonneg (by positivity) hT0
    have hinc : s n ⊆ {x | f x ≤ ((n : ℝ)+1)*T} := fun x hx => hx.2.le
    have hq := (hmoment _ ht).1
    have hqs : IntegrableOn q (s n) μ := hq.mono_set hinc
    have hw (x : X) (hx : x ∈ s n) : gaussianWeight f T x ≤ Real.exp (-(n : ℝ)) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ hTpos).mpr
      linarith [hx.1]
    have hfirst : (∫ x in s n, q x * gaussianWeight f T x ∂μ) ≤
        Real.exp (-(n : ℝ)) * (∫ x in {x | f x ≤ ((n : ℝ)+1)*T}, q x ∂μ) := by
      calc
        _ ≤ ∫ x in s n, Real.exp (-(n : ℝ)) * q x ∂μ :=
          setIntegral_mono_of_nonneg
            (fun x _ => mul_nonneg (hq0 x) (Real.exp_pos _).le)
            (fun x hx => by
              simpa [mul_comm, gaussianWeight] using
                mul_le_mul_of_nonneg_left (hw x hx) (hq0 x))
            (hqs.const_mul _)
        _ = Real.exp (-(n : ℝ)) * (∫ x in s n, q x ∂μ) := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (integral_mono_measure (Measure.restrict_mono hinc le_rfl)
            (ae_of_all _ hq0) hq) (Real.exp_pos _).le
    have hbase : 1 + ((n : ℝ)+1)*T ≤ ((n : ℝ)+2)*T := by nlinarith
    have hpow : (1 + ((n : ℝ)+1)*T)^(1 + ε) ≤
        ((n : ℝ)+2)^2 * T^(1 + ε) := by
      calc
        _ ≤ (((n : ℝ)+2)*T)^(1 + ε) := Real.rpow_le_rpow (by positivity) hbase hp
        _ = ((n : ℝ)+2)^(1 + ε) * T^(1 + ε) := Real.mul_rpow (by positivity) hT0
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (by simpa using (Real.rpow_le_rpow_of_exponent_le
            (show (1 : ℝ) ≤ (n : ℝ)+2 by nlinarith [Nat.cast_nonneg (α := ℝ) n])
            (show 1 + ε ≤ (2 : ℝ) by linarith)))
          (Real.rpow_nonneg hT0 _)
    calc
      _ ≤ Real.exp (-(n : ℝ)) * (C * (1 + ((n : ℝ)+1)*T)^(1 + ε)) :=
        hfirst.trans (mul_le_mul_of_nonneg_left (hmoment _ ht).2 (Real.exp_pos _).le)
      _ ≤ Real.exp (-(n : ℝ)) * (C * (((n : ℝ)+2)^2 * T^(1 + ε))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC.le) (Real.exp_pos _).le
      _ = _ := by dsimp [b]; ring
  have hnonneg (x : X) : 0 ≤ q x * gaussianWeight f T x :=
    mul_nonneg (hq0 x) (Real.exp_pos _).le
  have hlocal (n : ℕ) : IntegrableOn (fun x => q x * gaussianWeight f T x) (s n) μ := by
    have ht : 0 ≤ ((n : ℝ)+1)*T := mul_nonneg (by positivity) hT0
    have hinc : s n ⊆ {x | f x ≤ ((n : ℝ)+1)*T} := fun x hx => hx.2.le
    have hq := (hmoment _ ht).1.mono_set hinc
    have hg : Measurable (gaussianWeight f T) := by unfold gaussianWeight; fun_prop
    apply hq.mul_bdd (c := Real.exp (-(n : ℝ))) hg.aestronglyMeasurable
    apply (ae_restrict_iff' (hs n)).mpr
    exact ae_of_all μ (fun x hx => by
      change ‖Real.exp (-f x / T)‖ ≤ Real.exp (-(n : ℝ))
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      apply (div_le_iff₀ hTpos).mpr
      linarith [hx.1])
  have hnorm : Summable (fun n : ℕ =>
      ∫ x in s n, ‖q x * gaussianWeight f T x‖ ∂μ) := by
    simp_rw [Real.norm_of_nonneg (hnonneg _)]
    exact (hb.mul_right (C * T^(1 + ε))).of_nonneg_of_le
      (fun n => integral_nonneg hnonneg) hbound
  have hi : Integrable (fun x => q x * gaussianWeight f T x) μ := by
    have hu := integrableOn_iUnion_of_summable_integral_norm hlocal hnorm
    simpa only [hcover, IntegrableOn, Measure.restrict_univ] using hu
  refine ⟨hi, ?_⟩
  have hsum := hasSum_integral_iUnion hs hdisj
    (show IntegrableOn (fun x => q x * gaussianWeight f T x) (⋃ n, s n) μ by
      simpa only [hcover, IntegrableOn, Measure.restrict_univ] using hi)
  have hmain := hsum.summable.tsum_le_tsum hbound (hb.mul_right (C * T^(1 + ε)))
  rw [hsum.tsum_eq, hcover, Measure.restrict_univ] at hmain
  rw [tsum_mul_right] at hmain
  convert hmain using 1
  ring

end RicciFlow.VolumeDichotomy
