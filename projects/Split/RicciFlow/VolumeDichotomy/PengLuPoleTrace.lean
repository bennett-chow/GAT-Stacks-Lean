/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Terminal pole tests for subprobability densities and moving volume measures -/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.VolumeDichotomy

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- Smooth compact tests determine the Dirac trace even when mass can escape at infinity. -/
theorem tendsto_compact_test_of_subprobability_smooth_pole
    {F : Filter ι} (μ : ι → Measure M) (k : ι → M → ℝ) (p : M)
    (hk : ∀ᶠ i in F, AEStronglyMeasurable (k i) (μ i) ∧ (∀ᵐ x ∂μ i, 0 ≤ k i x) ∧
      (∫⁻ x, ENNReal.ofReal (k i x) ∂μ i) ≤ 1)
    (hp : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
      Tendsto (fun i => ∫ x, φ x * k i x ∂μ i) F (𝓝 (φ p)))
    {ψ : M → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun i => ∫ x, ψ x * k i x ∂μ i) F (𝓝 (ψ p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨φ, hclose, hsupport⟩ := hψ.exists_contMDiff_approx I ⊤
    (continuous_const (y := δ)) (fun _ => hδ)
  have hφ : HasCompactSupport (φ : M → ℝ) :=
    HasCompactSupport.of_support_subset_isCompact hc (hsupport.trans (subset_tsupport _))
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hψ
  obtain ⟨D, hD⟩ := hφ.exists_bound_of_continuous φ.contMDiff.continuous
  filter_upwards [hk, Metric.tendsto_nhds.mp (hp φ φ.contMDiff hφ) δ hδ] with i hi hlim
  obtain ⟨hkm, hpos, hm⟩ := hi
  have hi := (lintegral_ofReal_ne_top_iff_integrable hkm hpos).mp ((hm.trans_lt (by simp)).ne)
  have hmass : (∫ x, k i x ∂μ i) ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae hpos hkm]
    simpa using ENNReal.toReal_mono (by simp) hm
  have hψi := hi.bdd_mul hψ.aestronglyMeasurable (Eventually.of_forall hB)
  have hφi := hi.bdd_mul φ.contMDiff.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  have he := norm_integral_le_of_norm_le (f := fun x => (ψ x - φ x) * k i x)
    (hi.const_mul δ) (hpos.mono fun x hx => by
      rw [norm_mul, Real.norm_eq_abs (k i x), abs_of_nonneg hx]
      exact mul_le_mul_of_nonneg_right (le_of_lt (by
        simpa only [← dist_eq_norm, dist_comm] using hclose x)) hx)
  simp_rw [sub_mul] at he
  rw [integral_sub hψi hφi, integral_const_mul, Real.norm_eq_abs] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left hmass hδ.le)
  have htri := dist_triangle4 (∫ x, ψ x * k i x ∂μ i) (∫ x, φ x * k i x ∂μ i) (φ p) (ψ p)
  rw [Real.dist_eq] at hlim ⊢
  have hep := hclose p
  simp only [Real.dist_eq, mul_one] at htri he' hep
  dsimp only [δ] at *
  linarith

end RicciFlow.VolumeDichotomy
