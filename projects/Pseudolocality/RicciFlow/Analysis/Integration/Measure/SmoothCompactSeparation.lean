/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Smooth compact tests separate continuous densities on noncompact manifolds -/
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Integration.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

/-- Nonnegative integrals against every nonnegative smooth compact test detect
pointwise nonnegativity of a continuous density on the original manifold. -/
theorem nonneg_of_smooth_compact_integral_tests
    {f : M → ℝ} (hf : Continuous f)
    (htest : ∀ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → 0 ≤ ∫ x, f x * χ x ∂μ) : ∀ x, 0 ≤ f x := by
  intro x
  by_contra hn
  have hx : f x < 0 := lt_of_not_ge hn
  obtain ⟨χ, hχ, hc, hone, hs, hb⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) (isCompact_singleton (x := x)) (isOpen_lt hf continuous_const)
    (singleton_subset_iff.mpr hx)
  have hχx : χ x = 1 := by
    rw [nhdsSet_singleton] at hone
    exact hone.eq_of_nhds
  have hχ0 : ∀ y, 0 ≤ χ y := fun y => (hb ⟨y, rfl⟩).1
  have hv : Continuous (fun y => -f y * χ y) := hf.neg.mul hχ.continuous
  have hi : Integrable (fun y => -f y * χ y) μ :=
    hv.integrable_of_hasCompactSupport hc.mul_left
  have hp : ∀ y, 0 ≤ -f y * χ y := by
    intro y
    by_cases hy : y ∈ tsupport χ
    · exact mul_nonneg (neg_nonneg.mpr (hs hy).le) (hχ0 y)
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hz : (∫ y, -f y * χ y ∂μ) = 0 := by
    apply le_antisymm _ (integral_nonneg hp)
    simpa only [neg_mul, integral_neg] using neg_nonpos.mpr (htest χ hχ hc hχ0)
  have hae := (integral_eq_zero_iff_of_nonneg hp hi).mp hz
  have he := Measure.eq_of_ae_eq hae hv continuous_const
  have hzero := congrFun he x
  simp only [hχx, mul_one, Pi.zero_apply] at hzero
  linarith

/-- Ordered smooth compact test pairings detect pointwise order of continuous
original densities, with actual integrability provided by each compact support. -/
theorem le_of_smooth_compact_integral_tests
    {f g : M → ℝ} (hf : Continuous f) (hg : Continuous g)
    (htest : ∀ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      (∀ x, 0 ≤ χ x) → (∫ x, f x * χ x ∂μ) ≤ ∫ x, g x * χ x ∂μ) :
    ∀ x, f x ≤ g x := by
  have hn := nonneg_of_smooth_compact_integral_tests (I := I) (μ := μ) (hg.sub hf) (by
    intro χ hχ hc hp
    have hfi := (hf.mul hχ.continuous).integrable_of_hasCompactSupport (μ := μ) hc.mul_left
    have hgi := (hg.mul hχ.continuous).integrable_of_hasCompactSupport (μ := μ) hc.mul_left
    change 0 ≤ ∫ x, (g x - f x) * χ x ∂μ
    have he : (∫ x, (g x - f x) * χ x ∂μ) =
        (∫ x, g x * χ x ∂μ) - ∫ x, f x * χ x ∂μ := by
      calc
        _ = ∫ x, g x * χ x - f x * χ x ∂μ := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => sub_mul (g x) (f x) (χ x)
        _ = _ := integral_sub hgi hfi
    rw [he]
    exact sub_nonneg.mpr (htest χ hχ hc hp))
  exact fun x => sub_nonneg.mp (hn x)

/-- Smooth compact test pairings determine a continuous density pointwise on a
possibly noncompact original manifold. The actual measure is locally finite and
positive on nonempty open sets; no finite total volume is required. -/
theorem eq_of_smooth_compact_integral_tests
    {f g : M → ℝ} (hf : Continuous f) (hg : Continuous g)
    (htest : ∀ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ → HasCompactSupport χ →
      (∫ x, f x * χ x ∂μ) = ∫ x, g x * χ x ∂μ) : f = g := by
  have hfg := le_of_smooth_compact_integral_tests (I := I) hf hg
    (fun χ hχ hc _ => (htest χ hχ hc).le)
  have hgf := le_of_smooth_compact_integral_tests (I := I) hg hf
    (fun χ hχ hc _ => (htest χ hχ hc).ge)
  exact funext fun x => le_antisymm (hfg x) (hgf x)

end RicciFlow.Analysis.Integration.Measure
