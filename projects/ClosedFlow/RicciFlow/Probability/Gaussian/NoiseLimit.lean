/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.SmoothedLaw
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Removing actual independent Gaussian noise

For continuous signed data on a compact probability space, the actual moments
of `h(y) + ε*w` converge to those of `h` as `ε → 0`. The Gaussian variable is
unbounded; its genuine second moment supplies domination for `1 ≤ p ≤ 2`.
The matching energy limit and an inequality receiver are the final analytic
noise-removal step of the lower-exponent transfer for Bamler's Theorem 11.1.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {h N : X → ℝ}

/-- The actual noisy signed function has every finite Gaussian-product moment. -/
theorem gaussianNoise_memLp (hh : Continuous h) (ε : ℝ) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    MemLp (fun z : X × ℝ => h z.1 + ε * z.2) q (μ.prod (gaussianReal 0 1)) :=
  ((hh.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).comp_fst
    (gaussianReal 0 1)).add
    (((memLp_id_gaussianReal' (μ := 0) (v := 1) q hq).comp_snd μ).const_mul ε)

/-- All positive powered absolute moments are genuine integrable functions,
including at zero noise and for signed or atomic input. -/
theorem integrable_gaussianNoise_moment (hh : Continuous h) (ε : ℝ)
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun z : X × ℝ => |h z.1 + ε * z.2| ^ p)
      (μ.prod (gaussianReal 0 1)) := by
  have hlp := gaussianNoise_memLp (μ := μ) hh ε (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
    hlp.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top

/-- Independent centered Gaussian noise preserves the actual signed mean. -/
theorem integral_gaussianNoise_mean (hh : Continuous h) (ε : ℝ) :
    (∫ z : X × ℝ, (h z.1 + ε * z.2) ∂μ.prod (gaussianReal 0 1)) = ∫ y, h y ∂μ := by
  have hh1 : MemLp h 1 μ :=
    hh.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw1 : MemLp (fun w : ℝ => w) 1 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by norm_num)
  rw [integral_add ((hh1.comp_fst (gaussianReal 0 1)).integrable le_rfl)
    (((hw1.comp_snd μ).const_mul ε).integrable le_rfl),
    integral_fun_fst, integral_const_mul,
    integral_fun_snd (μ := μ) (ν := gaussianReal 0 1) (fun w : ℝ => w)]
  simp only [probReal_univ, one_smul, integral_id_gaussianReal, mul_zero, add_zero]

/-- The actual Gaussian-product `p`-moment converges to the original signed
data's absolute moment. Both sharp interpolation endpoints are included. -/
theorem tendsto_gaussianNoise_moment (hh : Continuous h) {p : ℝ} (hp : p ∈ Icc 1 2) :
    Tendsto (fun ε : ℝ => ∫ z : X × ℝ, |h z.1 + ε * z.2| ^ p
      ∂μ.prod (gaussianReal 0 1)) (𝓝 0) (𝓝 (∫ y, |h y| ^ p ∂μ)) := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp.1
  let A : X × ℝ → ℝ := fun z => 1 + |h z.1| + |z.2|
  have hA1 (z : X × ℝ) : 1 ≤ A z := by
    dsimp [A]
    linarith [abs_nonneg (h z.1), abs_nonneg z.2]
  have hh2 : MemLp h 2 μ :=
    hh.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw2 := memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)
  have hA2 : MemLp A 2 (μ.prod (gaussianReal 0 1)) := by
    exact ((memLp_const (1 : ℝ)).add (hh2.comp_fst (gaussianReal 0 1)).norm).add
      (hw2.comp_snd μ).norm
  have hi : Integrable (fun z => A z ^ 2) (μ.prod (gaussianReal 0 1)) := hA2.integrable_sq
  have hb : ∀ᶠ ε : ℝ in 𝓝 0, ∀ᵐ z ∂μ.prod (gaussianReal 0 1),
      ‖|h z.1 + ε * z.2| ^ p‖ ≤ A z ^ 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0)
      (by norm_num : (0 : ℝ) < 1)] with ε hε
    have he : |ε| ≤ 1 := abs_le.mpr ⟨hε.1.le, hε.2.le⟩
    apply Eventually.of_forall
    intro z
    have hz : |h z.1 + ε * z.2| ≤ A z := by
      calc
        |h z.1 + ε * z.2| ≤ |h z.1| + |ε * z.2| := abs_add_le _ _
        _ = |h z.1| + |ε| * |z.2| := by rw [abs_mul]
        _ ≤ |h z.1| + 1 * |z.2| :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right he (abs_nonneg _))
        _ ≤ A z := by dsimp [A]; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      |h z.1 + ε * z.2| ^ p ≤ A z ^ p := Real.rpow_le_rpow (abs_nonneg _) hz hp0
      _ ≤ A z ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (hA1 z) hp.2
      _ = A z ^ 2 := Real.rpow_two _
  have hl : ∀ᵐ z ∂μ.prod (gaussianReal 0 1),
      Tendsto (fun ε : ℝ => |h z.1 + ε * z.2| ^ p) (𝓝 0) (𝓝 (|h z.1| ^ p)) := by
    apply Eventually.of_forall
    intro z
    have hcz : Continuous (fun ε : ℝ => |h z.1 + ε * z.2| ^ p) :=
      (continuous_const.add (continuous_id.mul continuous_const)).abs.rpow_const
        (fun _ => Or.inr hp0)
    simpa only [zero_mul, add_zero] using hcz.tendsto 0
  have ht := tendsto_integral_filter_of_dominated_convergence (fun z => A z ^ 2)
    (Eventually.of_forall (fun ε =>
      (integrable_gaussianNoise_moment hh ε
        (lt_of_lt_of_le zero_lt_one hp.1)).aestronglyMeasurable))
    hb hi hl
  have hf : (∫ z : X × ℝ, |h z.1| ^ p ∂μ.prod (gaussianReal 0 1)) =
      ∫ y, |h y| ^ p ∂μ := by
    simpa only [probReal_univ, one_smul] using
      (integral_fun_fst (μ := μ) (ν := gaussianReal 0 1) (fun y => |h y| ^ p))
  rwa [hf] at ht

/-- The matching compact-space energy has its exact zero-noise limit, including
zero elapsed time and zeros of the nonnegative energy density. -/
theorem tendsto_gaussianNoise_energy (hN : Continuous N) (hN0 : ∀ y, 0 ≤ N y)
    {τ p : ℝ} (hτ : 0 ≤ τ) (hp : p ∈ Icc 1 2) :
    Tendsto (fun ε : ℝ => ∫ y, (ε ^ 2 / 2 + τ * N y) ^ (p / 2) ∂μ) (𝓝 0)
      (𝓝 (τ ^ (p / 2) * ∫ y, N y ^ (p / 2) ∂μ)) := by
  have hp0 : 0 ≤ p / 2 := by linarith [hp.1]
  have hc : Continuous (fun z : ℝ × X => (z.1 ^ 2 / 2 + τ * N z.2) ^ (p / 2)) :=
    (((continuous_fst.pow 2).div_const 2).add
      (continuous_const.mul (hN.comp continuous_snd))).rpow_const (fun _ => Or.inr hp0)
  have hI : Continuous (fun ε : ℝ => ∫ y, (ε ^ 2 / 2 + τ * N y) ^ (p / 2) ∂μ) := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support isCompact_univ hc.continuousOn
      (fun _ _ _ hy => (hy (mem_univ _)).elim)
  have he : (∫ y, ((0 : ℝ) ^ 2 / 2 + τ * N y) ^ (p / 2) ∂μ) =
      τ ^ (p / 2) * ∫ y, N y ^ (p / 2) ∂μ := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_add]
    simp_rw [Real.mul_rpow hτ (hN0 _)]
    exact integral_const_mul _ _
  simpa only [he] using hI.tendsto 0

/-- A fixed-coefficient inequality for the actual positive-noise moments passes
to the original law. The signed mean is kept inside its absolute powered term. -/
theorem moment_le_of_gaussianNoise_bounds (hh : Continuous h) (hN : Continuous N)
    (hN0 : ∀ y, 0 ≤ N y) {τ p C : ℝ} (hτ : 0 ≤ τ) (hp : p ∈ Icc 1 2)
    (hnoise : ∀ ε : ℝ, 0 < ε →
      (∫ z : X × ℝ, |h z.1 + ε * z.2| ^ p ∂μ.prod (gaussianReal 0 1)) ≤
        C * ((∫ y, (ε ^ 2 / 2 + τ * N y) ^ (p / 2) ∂μ) + |∫ y, h y ∂μ| ^ p)) :
    (∫ y, |h y| ^ p ∂μ) ≤
      C * (τ ^ (p / 2) * (∫ y, N y ^ (p / 2) ∂μ) + |∫ y, h y ∂μ| ^ p) := by
  have hleft := (tendsto_gaussianNoise_moment (μ := μ) hh hp).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hright := (((tendsto_gaussianNoise_energy (μ := μ) hN hN0 hτ hp).add_const
    (|∫ y, h y ∂μ| ^ p)).const_mul C).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  exact le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) hleft hright
    (eventually_nhdsWithin_of_forall (fun ε hε => hnoise ε hε))

end ProbabilityTheory
