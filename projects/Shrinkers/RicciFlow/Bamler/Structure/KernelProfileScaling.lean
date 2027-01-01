/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelProfile

/-!
# Physical-time scaling of the Gaussian kernel profile

Multiplying the actual kernel by `tau^(n/2)` removes its dimensional scaling.
The spatial Lipschitz coefficient scales by `1 / sqrt tau`. These identities
implement the normalization in Bamler III `Prop_inheriting_bounds` without
changing the Ricci flow or its heat kernel.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- The Nash gradient coefficient has the inverse-length scaling law. -/
theorem sqrt_nash_coefficient_scaling (n : ℕ) {tau : ℝ} (htau : 0 < tau) (R : ℝ) :
    Real.sqrt ((n : ℝ) / (2 * tau) - R / tau) =
      Real.sqrt ((n : ℝ) / 2 - R) / Real.sqrt tau := by
  rw [show (n : ℝ) / (2 * tau) - R / tau = ((n : ℝ) / 2 - R) / tau by ring]
  exact Real.sqrt_div' _ htau.le

/-- The Gaussian profile's Lipschitz coefficient scales by inverse length. -/
theorem kernelProfileLipschitz_scaling (n : ℕ) {tau : ℝ} (htau : 0 < tau) (R : ℝ) :
    (kernelProfileLipschitz n tau (R / tau) : ℝ) =
      (kernelProfileLipschitz n 1 R : ℝ) / Real.sqrt tau := by
  change (2 / Real.sqrt tau + Real.sqrt ((n : ℝ) / (2 * tau) - R / tau)) / 2 =
    ((2 / Real.sqrt 1 + Real.sqrt ((n : ℝ) / (2 * 1) - R)) / 2) / Real.sqrt tau
  rw [sqrt_nash_coefficient_scaling n htau R, Real.sqrt_one]
  simp only [mul_one, div_one]
  ring

/-- The logarithmic profile factor separates into the unit coefficient and
the dimensional time normalization. -/
theorem kernelProfileLogFactor_scaling (n : ℕ) {tau : ℝ} (htau : 0 < tau) (R : ℝ) :
    kernelProfileLogFactor n tau (R / tau) =
      kernelProfileLogFactor n 1 R - Real.log (tau ^ ((n : ℝ) / 2)) := by
  simp only [kernelProfileLogFactor, div_mul_cancel₀ R htau.ne', mul_one,
    Real.one_rpow, Real.log_one, sub_zero]

/-- Multiplying the physical-time profile factor by the dimensional density
scale gives exactly the unit coefficient. -/
theorem rpow_mul_exp_kernelProfileLogFactor (n : ℕ) {tau : ℝ}
    (htau : 0 < tau) (R : ℝ) :
    tau ^ ((n : ℝ) / 2) * Real.exp (kernelProfileLogFactor n tau (R / tau)) =
      Real.exp (kernelProfileLogFactor n 1 R) := by
  rw [kernelProfileLogFactor_scaling n htau R, Real.exp_sub,
    Real.exp_log (Real.rpow_pos_of_pos htau _)]
  exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos htau _).ne'

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The normalized actual kernel has a Gaussian profile with the same unit
coefficient at every positive time scale. The entropy is evaluated in the
original flow, with the original reference time. -/
theorem normalized_kernel_eq_gaussian_profile
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (R : ℝ)
    (hR : ∀ y, R / (t - s) ≤ metricScalarAt (S.family.metric s) y) (y : M) :
    ∃ w : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ w ∧ (∀ x, 1 ≤ w x) ∧
      (∀ x z, edist (w x) (w z) ≤
        ENNReal.ofReal ((kernelProfileLipschitz (Module.finrank ℝ E) 1 R : ℝ) /
          Real.sqrt (t - s)) * riemannianEDistOf (S.family.metric t) x z) ∧
      ∀ x, (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * K x t y s =
        Real.exp (kernelProfileLogFactor (Module.finrank ℝ E) 1 R) *
          Real.exp (-(w x) ^ 2 - pointedNashEntropy S.family.metric K s t x) := by
  obtain ⟨w, hw, hw1, hLip, hprof⟩ := kernel_eq_gaussian_profile S hS hK hg
    hflow hcarrier has hst htb hn (R / (t - s)) hR y
  refine ⟨w, hw, hw1, ?_, ?_⟩
  · intro x z
    rw [← kernelProfileLipschitz_scaling _ (sub_pos.mpr hst), ENNReal.ofReal_coe_nnreal]
    exact hLip x z
  · intro x
    rw [hprof, ← mul_assoc, rpow_mul_exp_kernelProfileLogFactor _ (sub_pos.mpr hst)]

end RicciFlow.Bamler.Structure
