/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.EntropyGenerator
import RicciFlow.Analysis.Gaussian.MehlerEntropyLimit

/-! # Exact entropy dissipation for the explicit Mehler evolution -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The mass-corrected Gaussian entropy of the actual Mehler evolution has
derivative exactly minus its Fisher information at every positive time. -/
theorem hasDerivAt_gaussianEntropy_mehler {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    {ε B D H : ℝ} (hε : 0 < ε) (hpos : ∀ x, ε ≤ h x)
    (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ H) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => gaussianEntropy (mehler h s))
      (-(∫ x, fisherDensity (mehler h t) x ∂stdGaussian E)) t := by
  let P := mehler h
  let K := 1 + max |Real.log ε| |Real.log B|
  let G (x : E) := (Module.finrank ℝ E : ℝ) * H + D * ‖x‖
  have h1 : ContDiff ℝ 1 h := hh.of_le (by norm_num)
  have hD0 : 0 ≤ D := (norm_nonneg (fderiv ℝ h 0)).trans (hD 0)
  have hH0 : 0 ≤ H := (norm_nonneg (fderiv ℝ (fderiv ℝ h) 0)).trans (hH 0)
  have hp (s : ℝ) (x : E) : ε ≤ P s x :=
    (mehler_mem_Icc hh.continuous (fun y =>
      ⟨hpos y, (le_abs_self _).trans (hB y)⟩) s x).1
  have hpb (s : ℝ) (x : E) : ‖P s x‖ ≤ B := norm_mehler_le hB s x
  have hpc (s : ℝ) : ContDiff ℝ 2 (P s) := contDiff_two_mehler hh hB hD hH s
  have hpd {s : ℝ} (hs : 0 ≤ s) (x : E) : ‖fderiv ℝ (P s) x‖ ≤ D := by
    apply (norm_fderiv_mehler_le h1 hB hD s x).trans
    exact mul_le_of_le_one_left hD0 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  have hph {s : ℝ} (hs : 0 ≤ s) (x : E) : ‖fderiv ℝ (fderiv ℝ (P s)) x‖ ≤ H := by
    apply (norm_fderiv_fderiv_mehler_le hh hB hD hH s x).trans
    exact mul_le_of_le_one_left hH0 (Real.exp_le_one_iff.mpr (by linarith))
  have hk (s : ℝ) (x : E) : ‖1 + Real.log (P s x)‖ ≤ K := by
    have hl : |Real.log (P s x)| ≤ max |Real.log ε| |Real.log B| :=
      abs_le_max_abs_abs (Real.log_le_log hε (hp s x))
        (Real.log_le_log (hε.trans_le (hp s x)) ((le_abs_self _).trans (hpb s x)))
    apply (norm_add_le (1 : ℝ) _).trans
    simpa only [norm_one, Real.norm_eq_abs] using add_le_add_right hl 1
  let d (s : ℝ) (x : E) := ornsteinUhlenbeck (P s) x * (1 + Real.log (P s x))
  have hd {s : ℝ} (hs : 0 < s) (x : E) :
      HasDerivAt (fun u => P u x * Real.log (P u x)) (d s x) s := by
    have hu := hasDerivAt_mehler_generator hh hB hD hH hs x
    have hc := (Real.hasDerivAt_mul_log (hε.trans_le (hp s x)).ne').comp s hu
    simpa only [Function.comp_def, d, P, mul_comm, add_comm] using hc
  have hdc (s : ℝ) : Continuous (d s) :=
    (continuous_ornsteinUhlenbeck (hpc s)).mul
      (continuous_const.add ((hpc s).continuous.log (fun x => (hε.trans_le (hp s x)).ne')))
  have hdi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdGaussian E) (s := Set.Ioi 0) (x₀ := t)
    (F := fun s x => P s x * Real.log (P s x)) (F' := d)
    (bound := fun x => G x * K) (Ioi_mem_nhds ht)
    (Eventually.of_forall fun s =>
      (Real.continuous_mul_log.comp (hpc s).continuous).aestronglyMeasurable)
    (integrable_comp_mehler hh.continuous hB Real.continuous_mul_log t)
    (hdc t).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => by
      dsimp only [d]
      rw [norm_mul]
      have hG := norm_ornsteinUhlenbeck_le (hpd hs.le) (hph hs.le) x
      exact mul_le_mul hG (hk s x) (norm_nonneg _) ((norm_nonneg _).trans hG))
    (((integrable_const _).add (IsGaussian.integrable_id.norm.const_mul D)).mul_const K)
    (Eventually.of_forall fun x s hs => hd hs x)
  have he := (integral_ornsteinUhlenbeck_entropy (hpc t) hε (hp t) (hpb t)
    (hpd ht.le) (hph ht.le)).2
  have htime : HasDerivAt (fun s => ∫ x, P s x * Real.log (P s x) ∂stdGaussian E)
      (-(∫ x, fisherDensity (P t) x ∂stdGaussian E)) t := he ▸ hdi.2
  have hi : Integrable h (stdGaussian E) :=
    (integrable_const B).mono' hh.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  apply (htime.sub_const ((∫ x, h x ∂stdGaussian E) *
    Real.log (∫ x, h x ∂stdGaussian E))).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  dsimp only [gaussianEntropy, P]
  rw [integral_mehler hi hs.le]

end RicciFlow.Analysis.Gaussian
