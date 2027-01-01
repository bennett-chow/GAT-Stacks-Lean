/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.DirichletIdentity
import RicciFlow.Analysis.Gaussian.MehlerGradient
import RicciFlow.Analysis.Gaussian.MehlerEntropyLimit
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Gradient contraction and L2 dissipation for the Mehler operator -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter InnerProductSpace Set
open scoped Topology RealInnerProductSpace NNReal ENNReal
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The actual Mehler operator contracts gradient energy by exp(-2t).
Integrability of both gradient-square terms follows from the stated C1 bounds. -/
theorem integrable_and_integral_gradient_sq_mehler_le {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    {B D : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => ‖fderiv ℝ (mehler h t) x‖ ^ 2) (stdGaussian E) ∧
      (∫ x, ‖fderiv ℝ (mehler h t) x‖ ^ 2 ∂stdGaussian E) ≤
        Real.exp (-2 * t) * ∫ x, ‖fderiv ℝ h x‖ ^ 2 ∂stdGaussian E := by
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ h 0)).trans (hD 0)
  have hdf := hh.continuous_fderiv (by norm_num)
  have hi : Integrable (fun x => ‖fderiv ℝ h x‖ ^ 2) (stdGaussian E) :=
    (integrable_const (D ^ 2)).mono' (hdf.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact (sq_le_sq₀ (norm_nonneg _) hD0).mpr (hD x))
  have hp (x : E) : ‖fderiv ℝ (mehler h t) x‖ ^ 2 ≤
      Real.exp (-2 * t) * mehler (fun y => ‖fderiv ℝ h y‖ ^ 2) t x := by
    have hcs := norm_mehler_sq_le_weighted (w := fun _ : E => (1 : ℝ))
      continuous_const hdf (ε := 1) (B := 1) (by norm_num) (fun _ => le_rfl)
      (fun _ => by norm_num) hD t x
    simp only [mehler_const, div_one, one_mul] at hcs
    have he : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [fderiv_mehler hh hB hD, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), mul_pow, he]
    exact mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
  have hc : Continuous (fun x => ‖fderiv ℝ (mehler h t) x‖ ^ 2) :=
    ((contDiff_one_mehler hh hB hD t).continuous_fderiv (by norm_num)).norm.pow 2
  have hm := (integrable_mehler hi ht).const_mul (Real.exp (-2 * t))
  have ho : Integrable (fun x => ‖fderiv ℝ (mehler h t) x‖ ^ 2) (stdGaussian E) :=
    hm.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hp x)
  refine ⟨ho, ?_⟩
  have hint := integral_mono ho hm hp
  rwa [integral_const_mul, integral_mehler hi ht] at hint

/-- The squared L2 norm of the actual Mehler evolution dissipates at twice
the gradient energy. Time zero is excluded from this derivative statement. -/
theorem hasDerivAt_integral_sq_mehler {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {B D H : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, mehler h s x ^ 2 ∂stdGaussian E)
      (-2 * (∫ x, ‖fderiv ℝ (mehler h t) x‖ ^ 2 ∂stdGaussian E)) t := by
  let P := mehler h
  let G (x : E) := (Module.finrank ℝ E : ℝ) * H + D * ‖x‖
  have h1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ h 0)).trans (hD 0)
  have hH0 : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ h) 0)).trans (hH 0)
  have hpb (s : ℝ) (x : E) : ‖P s x‖ ≤ B := norm_mehler_le hB s x
  have hpc (s : ℝ) : ContDiff ℝ 2 (P s) := contDiff_two_mehler hh hB hD hH s
  have hpd {s : ℝ} (hs : 0 ≤ s) (x : E) : ‖fderiv ℝ (P s) x‖ ≤ D := by
    apply (norm_fderiv_mehler_le h1 hB hD s x).trans
    exact mul_le_of_le_one_left hD0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hph {s : ℝ} (hs : 0 ≤ s) (x : E) : ‖fderiv ℝ (fderiv ℝ (P s)) x‖ ≤ H := by
    apply (norm_fderiv_fderiv_mehler_le hh hB hD hH s x).trans
    exact mul_le_of_le_one_left hH0 (Real.exp_le_one_iff.mpr (by linarith))
  let d (s : ℝ) (x : E) := 2 * (ornsteinUhlenbeck (P s) x * P s x)
  have hd {s : ℝ} (hs : 0 < s) (x : E) :
      HasDerivAt (fun u => P u x ^ 2) (d s x) s := by
    have hd := (hasDerivAt_mehler_generator hh hB hD hH hs x).pow 2
    convert hd using 1
    simp [d, P]
    ring
  have hdc (s : ℝ) : Continuous (d s) :=
    ((continuous_ornsteinUhlenbeck (hpc s)).mul (hpc s).continuous).const_mul 2
  have hdi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian E) (s := Ioi 0) (x₀ := t)
    (F := fun s x => P s x ^ 2) (F' := d)
    (bound := fun x => 2 * (G x * B)) (Ioi_mem_nhds ht)
    (Eventually.of_forall fun s => ((hpc s).continuous.pow 2).aestronglyMeasurable)
    (integrable_comp_mehler hh.continuous hB (continuous_id.pow 2) t)
    (hdc t).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => by
      dsimp only [d]
      rw [norm_mul, norm_mul, Real.norm_ofNat]
      have hG := norm_ornsteinUhlenbeck_le (hpd hs.le) (hph hs.le) x
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hG (hpb s x) (norm_nonneg _) ((norm_nonneg _).trans hG)) (by norm_num))
    ((((integrable_const _).add
      (IsGaussian.integrable_id.norm.const_mul D)).mul_const B).const_mul 2)
    (Eventually.of_forall fun x s hs => hd hs x)
  have he := (integral_ornsteinUhlenbeck_mul (hpc t) ((hpc t).of_le (by norm_num))
    (hpb t) (hpd ht.le) (hph ht.le) (hpd ht.le)).2
  have he' : (∫ x, d t x ∂stdGaussian E) =
      -2 * (∫ x, ‖fderiv ℝ (P t) x‖ ^ 2 ∂stdGaussian E) := by
    dsimp only [d]
    rw [integral_const_mul, he]
    have hp (x : E) : (∑ i, fderiv ℝ (P t) x (stdOrthonormalBasis ℝ E i) *
        fderiv ℝ (P t) x (stdOrthonormalBasis ℝ E i)) = ‖fderiv ℝ (P t) x‖ ^ 2 := by
      simpa only [pow_two] using ((stdOrthonormalBasis ℝ E).norm_dual (fderiv ℝ (P t) x)).symm
    simp_rw [hp]
    ring
  exact he' ▸ hdi.2


end RicciFlow.Analysis.Gaussian
