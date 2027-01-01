/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.SharpLogSobolevSmooth
import RicciFlow.Analysis.Sobolev.SignedMollification
import RicciFlow.Analysis.Entropy.WeightedContinuity

/-! # Sharp Euclidean logarithmic Sobolev for locally Lipschitz compact tests -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RicciFlow.Analysis.Euclidean

/-- The sharp Euclidean entropy inequality for every real compactly supported
locally Lipschitz test. The actual canonical gradient is used almost everywhere;
signed and zero tests are included, with no normalization imposed. -/
theorem sharp_logSobolev_of_locallyLipschitz {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (hc : HasCompactSupport f) :
    4 * τ * (∫ x, ‖gradient f x‖ ^ 2) - (∫ x, f x ^ 2 * Real.log (f x ^ 2)) +
      (∫ x, f x ^ 2) * Real.log (∫ x, f x ^ 2) ≥
        ((n : ℝ) + (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) * (∫ x, f x ^ 2) := by
  obtain ⟨K, hK, _, hfK, C, _, v, hv, huni, hae⟩ :=
    Sobolev.exists_smooth_compactSupport_uniform_derivative_approx hf hc
      isOpen_univ (subset_univ _)
  have hvc (j) : Continuous (v j) := (hv j).1.continuous
  have hvs (j) : tsupport (v j) ⊆ K := (hv j).2.1
  have hm := (Entropy.integral_weight_mul_continuous_tendsto_of_uniform_compact_support
    (μ := volume) (w := fun _ => (1 : ℝ)) (F := fun z : ℝ => z ^ 2)
    hK continuous_const (continuous_id.pow 2) (by simp) hvc hf.continuous hvs hfK huni).2.2
  simp only [one_mul] at hm
  have hent := (Entropy.integral_weight_mul_continuous_tendsto_of_uniform_compact_support
    (μ := volume) (w := fun _ => (1 : ℝ)) (F := fun z : ℝ => z ^ 2 * Real.log (z ^ 2))
    hK continuous_const (Real.continuous_mul_log.comp (continuous_id.pow 2))
    (by simp) hvc hf.continuous hvs hfK huni).2.2
  simp only [one_mul] at hent
  have he : Tendsto (fun j => ∫ x, ‖gradient (v j) x‖ ^ 2) atTop
      (𝓝 (∫ x, ‖gradient f x‖ ^ 2)) := by
    simpa only [gradient, LinearIsometryEquiv.norm_map] using
      Sobolev.tendsto_integral_sq_norm_fderiv_of_common_lipschitz_support
        hK hvs (fun j => (hv j).2.2) hae
  have hmasslog := Real.continuous_mul_log.continuousAt.tendsto.comp hm
  apply le_of_tendsto_of_tendsto
    (hm.const_mul ((n : ℝ) + (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)))
    (((he.const_mul (4 * τ)).sub hent).add hmasslog)
  apply Eventually.of_forall
  intro j
  exact sharp_logSobolev_of_contDiff_two hτ ((hv j).1.of_le (by simp))
    (hK.of_isClosed_subset (isClosed_tsupport _) (hvs j))

end RicciFlow.Analysis.Euclidean
