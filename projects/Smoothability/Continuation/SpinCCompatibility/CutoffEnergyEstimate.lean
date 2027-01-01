import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform first-derivative energy estimates for a fixed actual cutoff -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility

private theorem cutoff_scalar_energy_bound {a b v d B : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 ≤ v) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (hval : v ≤ B * a) (hder : d ≤ B * (a + b)) :
    v ^ 2 + d ^ 2 ≤ (3 * B ^ 2) * (a ^ 2 + b ^ 2) := by
  have h1 := (sq_le_sq₀ hv (mul_nonneg hB ha)).mpr hval
  have h2 := (sq_le_sq₀ hd (mul_nonneg hB (add_nonneg ha hb))).mpr hder
  have h3 := mul_le_mul_of_nonneg_left
    (show (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) by nlinarith [sq_nonneg (a - b)])
    (sq_nonneg B)
  nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg b)]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A single constant, chosen before the section, controls its cutoff value and derivative. -/
theorem exists_cutoff_pointwise_energy_bound {κ : E → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f g : E → F) (x : E), DifferentiableAt ℝ f x →
      g =ᶠ[𝓝 x] (fun y => κ y • f y) →
      ‖g x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2 ≤ C * (‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2) := by
  obtain ⟨A, hA⟩ := hκ.continuous.bounded_above_of_compact_support hκc
  obtain ⟨D, hD⟩ := (hκ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hκc.fderiv ℝ)
  let B := max 0 (max A D)
  have hB : 0 ≤ B := le_max_left _ _
  have hv (x : E) : ‖κ x‖ ≤ B := (hA x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hd (x : E) : ‖fderiv ℝ κ x‖ ≤ B :=
    (hD x).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨3 * B ^ 2, by positivity, fun f g x hf he => ?_⟩
  apply cutoff_scalar_energy_bound (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hB
  · rw [he.self_of_nhds, norm_smul]
    exact mul_le_mul_of_nonneg_right (hv x) (norm_nonneg _)
  · rw [he.fderiv_eq, fderiv_fun_smul ((hκ.differentiable (by simp)) x) hf]
    calc
      _ ≤ ‖κ x • fderiv ℝ f x‖ + ‖(fderiv ℝ κ x).smulRight (f x)‖ := norm_add_le _ _
      _ = ‖κ x‖ * ‖fderiv ℝ f x‖ + ‖fderiv ℝ κ x‖ * ‖f x‖ := by
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ B * ‖fderiv ℝ f x‖ + B * ‖f x‖ := add_le_add
        (mul_le_mul_of_nonneg_right (hv x) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hd x) (norm_nonneg _))
      _ = B * (‖f x‖ + ‖fderiv ℝ f x‖) := by ring

/-- Integrate a supported value/derivative estimate against the unchanged local measure. -/
theorem integral_supported_energy_le [MeasurableSpace E] {μ : Measure E}
    {K : Set E} (hK : MeasurableSet K) {f g : E → F} {C : ℝ}
    (hs : tsupport g ⊆ K)
    (hgv : MemLp g 2 μ) (hgd : MemLp (fderiv ℝ g) 2 μ)
    (hfv : MemLp f 2 (μ.restrict K)) (hfd : MemLp (fderiv ℝ f) 2 (μ.restrict K))
    (h : ∀ x ∈ K, ‖g x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2 ≤
      C * (‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2)) :
    (∫ x, ‖g x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2 ∂μ) ≤
      C * ∫ x in K, ‖f x‖ ^ 2 + ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hz : ∀ x, x ∉ K → ‖g x‖ ^ 2 + ‖fderiv ℝ g x‖ ^ 2 = 0 := by
    intro x hx
    have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hx (hs hh))
    have hd0 : fderiv ℝ g x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hx (hs (tsupport_fderiv_subset ℝ hh)))
    simp only [hg0, hd0, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← integral_const_mul]
  apply integral_mono_ae
    ((hgv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
      (hgd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))).integrableOn
    (((hfv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).add
      (hfd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))).const_mul C)
  exact (ae_restrict_mem hK).mono h

end Smoothability.SpinSpinCCompatibility
