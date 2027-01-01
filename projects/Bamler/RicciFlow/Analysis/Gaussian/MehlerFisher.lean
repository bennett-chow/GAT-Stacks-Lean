/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Gaussian.MehlerDerivative
import RicciFlow.Analysis.Integration.Integral.WeightedCauchySchwarz

/-! # Weighted Gaussian averaging and actual Fisher-information decay -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace RicciFlow.Analysis.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedSpace ℝ F] in
private theorem weighted_energy_bounds {w : E → ℝ} {v : E → F}
    (hw : Continuous w) (hv : Continuous v) {ε D : ℝ} (hε : 0 < ε)
    (hpos : ∀ x, ε ≤ w x) (hD : ∀ x, ‖v x‖ ≤ D) :
    Continuous (fun x => ‖v x‖ ^ 2 / w x) ∧
      ∀ x, ‖‖v x‖ ^ 2 / w x‖ ≤ D ^ 2 / ε := by
  have hD0 : 0 ≤ D := (norm_nonneg (v 0)).trans (hD 0)
  refine ⟨(hv.norm.pow 2).div hw (fun x => (hε.trans_le (hpos x)).ne'), ?_⟩
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hε.trans_le (hpos x)).le)]
  exact div_le_div₀ (sq_nonneg _) ((sq_le_sq₀ (norm_nonneg _) hD0).mpr (hD x))
    hε (hpos x)

/-- Weighted Cauchy--Schwarz for the actual Mehler average of a vector input. -/
theorem norm_mehler_sq_le_weighted {w : E → ℝ} {v : E → F}
    (hw : Continuous w) (hv : Continuous v) {ε B D : ℝ} (hε : 0 < ε)
    (hpos : ∀ x, ε ≤ w x) (hB : ∀ x, ‖w x‖ ≤ B) (hD : ∀ x, ‖v x‖ ≤ D)
    (t : ℝ) (x : E) :
    ‖mehler v t x‖ ^ 2 ≤ mehler w t x * mehler (fun y => ‖v y‖ ^ 2 / w y) t x := by
  obtain ⟨hc, hb⟩ := weighted_energy_bounds hw hv hε hpos hD
  have h := RicciFlow.Analysis.Integration.Integral.integrable_and_norm_integral_sq_le_weighted
    (integrable_mehler_integrand hw hB t x)
    (Eventually.of_forall fun y => hε.trans_le (hpos _))
    ((integrable_mehler_integrand hv hD t x).aestronglyMeasurable)
    (integrable_mehler_integrand hc hb t x)
  exact h.2

/-- The actual differential-norm Fisher density. On Euclidean space this is
the squared gradient norm divided by the positive density. -/
def fisherDensity (h : E → ℝ) (x : E) : ℝ := ‖fderiv ℝ h x‖ ^ 2 / h x

private theorem mehler_lower {h : E → ℝ} (hh : Continuous h) {ε B : ℝ}
    (hpos : ∀ x, ε ≤ h x) (hB : ∀ x, ‖h x‖ ≤ B) (t : ℝ) (x : E) :
    ε ≤ mehler h t x :=
  (mehler_mem_Icc hh (fun x => ⟨hpos x, (le_abs_self _).trans (hB x)⟩) t x).1

/-- Pointwise Fisher decay for the explicit operator, with the exact exp(-2t)
factor and the actual differential of the averaged function. -/
theorem fisherDensity_mehler_le {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    {ε B D : ℝ} (hε : 0 < ε) (hpos : ∀ x, ε ≤ h x)
    (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    (t : ℝ) (x : E) :
    fisherDensity (mehler h t) x ≤ Real.exp (-2 * t) * mehler (fisherDensity h) t x := by
  have hp : 0 < mehler h t x := hε.trans_le (mehler_lower hh.continuous hpos hB t x)
  have hcs := norm_mehler_sq_le_weighted hh.continuous (hh.continuous_fderiv (by simp))
    hε hpos hB hD t x
  have he : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  change ‖fderiv ℝ (mehler h t) x‖ ^ 2 / mehler h t x ≤ _
  rw [fderiv_mehler hh hB hD, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, he, div_le_iff₀ hp]
  have hm := mul_le_mul_of_nonneg_left hcs (Real.exp_pos (-2 * t)).le
  change Real.exp (-2 * t) * ‖mehler (fderiv ℝ h) t x‖ ^ 2 ≤
    Real.exp (-2 * t) * (mehler h t x * mehler (fisherDensity h) t x) at hm
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hm

/-- The actual Fisher density of the Mehler evolution is integrable and its
integral decays at the exact rate exp(-2t). All integrability is supplied. -/
theorem integrable_and_integral_fisher_mehler_le {h : E → ℝ} (hh : ContDiff ℝ 1 h)
    {ε B D : ℝ} (hε : 0 < ε) (hpos : ∀ x, ε ≤ h x)
    (hB : ∀ x, ‖h x‖ ≤ B) (hD : ∀ x, ‖fderiv ℝ h x‖ ≤ D)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fisherDensity (mehler h t)) (stdGaussian E) ∧
      (∫ x, fisherDensity (mehler h t) x ∂stdGaussian E) ≤
        Real.exp (-2 * t) * ∫ x, fisherDensity h x ∂stdGaussian E := by
  have hdf : Continuous (fderiv ℝ h) := hh.continuous_fderiv (by simp)
  obtain ⟨hfc, hfB⟩ := weighted_energy_bounds hh.continuous hdf hε hpos hD
  have hfi : Integrable (fisherDensity h) (stdGaussian E) :=
    (integrable_const (D ^ 2 / ε)).mono' hfc.aestronglyMeasurable
      (Eventually.of_forall hfB)
  have hderiv : Continuous (fderiv ℝ (mehler h t)) := by
    have heq : fderiv ℝ (mehler h t) = fun x =>
        Real.exp (-t) • mehler (fderiv ℝ h) t x := by
      funext x
      exact fderiv_mehler hh hB hD t x
    rw [heq]
    exact (continuous_mehler hdf hD t).const_smul (Real.exp (-t))
  have hp (x : E) : 0 < mehler h t x :=
    hε.trans_le (mehler_lower hh.continuous hpos hB t x)
  have hout : Continuous (fisherDensity (mehler h t)) :=
    (hderiv.norm.pow 2).div (continuous_mehler hh.continuous hB t) (fun x => (hp x).ne')
  have hout0 (x : E) : 0 ≤ fisherDensity (mehler h t) x := div_nonneg (sq_nonneg _) (hp x).le
  have hmajor := (integrable_mehler hfi ht).const_mul (Real.exp (-2 * t))
  have hle (x : E) := fisherDensity_mehler_le hh hε hpos hB hD t x
  have hoi : Integrable (fisherDensity (mehler h t)) (stdGaussian E) := by
    apply hmajor.mono' hout.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hout0 x)]
      exact hle x
  refine ⟨hoi, ?_⟩
  have hi := integral_mono hoi hmajor hle
  rwa [integral_const_mul, integral_mehler hfi ht] at hi

end RicciFlow.Analysis.Gaussian
