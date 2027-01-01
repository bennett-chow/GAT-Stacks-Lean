/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Smooth compact pole tests determine all bounded continuous pole tests -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Nonnegative unit-mass densities with a smooth compact weak pole converge
against every bounded continuous test. The base measures may vary and need not
have finite total mass. -/
theorem tendsto_density_test_of_smooth_compact_pole
    {l : Filter ι} (μ : ι → Measure M) (u : ι → M → ℝ) (p : M)
    (hu : ∀ᶠ i in l, Integrable (u i) (μ i) ∧ (∀ x, 0 ≤ u i x) ∧
      (∫ x, u i x ∂μ i) = 1)
    (hpole : ∀ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      Tendsto (fun i => ∫ x, u i x * χ x ∂μ i) l (𝓝 (χ p)))
    {f : M → ℝ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B) (hfb : ∀ x, |f x| ≤ B) :
    Tendsto (fun i => ∫ x, u i x * f x ∂μ i) l (𝓝 (f p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hopen : IsOpen {x : M | |f x - f p| < ε / 2} :=
    isOpen_lt ((hf.sub continuous_const).abs) continuous_const
  have hp : p ∈ {x : M | |f x - f p| < ε / 2} := by
    simpa only [mem_ofPred_eq, sub_self, abs_zero] using half_pos hε
  obtain ⟨χ, hχ, hc, hone, hs, hrange⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) (isCompact_singleton (x := p)) hopen (singleton_subset_iff.mpr hp)
  have hχp : χ p = 1 := by
    rw [nhdsSet_singleton] at hone
    exact hone.eq_of_nhds
  have hχ0 (x : M) : 0 ≤ χ x := (hrange ⟨x, rfl⟩).1
  have hχ1 (x : M) : χ x ≤ 1 := (hrange ⟨x, rfl⟩).2
  have hχnorm (x : M) : ‖χ x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hχ0 x)] using hχ1 x
  have hpoint (x : M) : |f x - f p| ≤ ε / 2 + 2 * B * (1 - χ x) := by
    by_cases hx : x ∈ tsupport χ
    · exact (hs hx).le.trans (by nlinarith [mul_nonneg hB (sub_nonneg.mpr (hχ1 x))])
    · rw [image_eq_zero_of_notMem_tsupport hx, sub_zero, mul_one]
      have hb : |f x - f p| ≤ 2 * B :=
        (abs_sub (f x) (f p)).trans (by linarith [hfb x, hfb p])
      linarith
  let δ := ε / (2 * (2 * B + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hlim := hpole χ hχ hc
  rw [hχp, Metric.tendsto_nhds] at hlim
  filter_upwards [hu, hlim δ hδ] with i hi hclose
  have hχi : Integrable (fun x => u i x * χ x) (μ i) :=
    hi.1.mul_bdd hχ.continuous.aestronglyMeasurable (Eventually.of_forall hχnorm)
  have hfi : Integrable (fun x => u i x * f x) (μ i) :=
    hi.1.mul_bdd hf.aestronglyMeasurable (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hfb x)
  have hconst := hi.1.mul_const (f p)
  have hmajor : Integrable
      (fun x => u i x * (ε / 2 + 2 * B) - 2 * B * (u i x * χ x)) (μ i) :=
    (hi.1.mul_const _).sub (hχi.const_mul _)
  have hbound := norm_integral_le_of_norm_le (f := fun x => u i x * (f x - f p))
    hmajor (Eventually.of_forall fun x => by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hi.2.1 x), Real.norm_eq_abs]
    have hh := mul_le_mul_of_nonneg_left (hpoint x) (hi.2.1 x)
    nlinarith only [hh])
  have hdiffEq : (∫ x, u i x * (f x - f p) ∂μ i) =
      (∫ x, u i x * f x ∂μ i) - f p := by
    simp_rw [mul_sub]
    rw [integral_sub hfi hconst, integral_mul_const, hi.2.2, one_mul]
  have hmajorEq : (∫ x, u i x * (ε / 2 + 2 * B) - 2 * B * (u i x * χ x) ∂μ i) =
      ε / 2 + 2 * B * (1 - ∫ x, u i x * χ x ∂μ i) := by
    rw [integral_sub (hi.1.mul_const _) (hχi.const_mul _), integral_mul_const,
      integral_const_mul, hi.2.2]
    ring
  rw [hdiffEq, Real.norm_eq_abs, hmajorEq] at hbound
  have hclose' : 1 - (∫ x, u i x * χ x ∂μ i) < δ := by
    have hh : |(∫ x, u i x * χ x ∂μ i) - 1| < δ := hclose
    linarith [neg_lt_of_abs_lt hh]
  rw [Real.dist_eq]
  calc
    _ ≤ ε / 2 + 2 * B * (1 - ∫ x, u i x * χ x ∂μ i) := hbound
    _ ≤ ε / 2 + 2 * B * δ := by gcongr
    _ < ε := by
      have heq : δ * (2 * (2 * B + 1)) = ε := by
        dsimp only [δ]
        exact div_mul_cancel₀ _ (by positivity)
      nlinarith

end RicciFlow.Analysis.Integration.Measure
