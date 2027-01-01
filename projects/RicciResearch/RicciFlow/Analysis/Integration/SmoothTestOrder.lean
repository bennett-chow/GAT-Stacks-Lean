/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Smooth nonnegative tests detect pointwise order for continuous
functions on a compact manifold with an open-positive finite measure. -/

noncomputable section
open Set Function MeasureTheory
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

/-- A continuous function whose integral against every nonnegative smooth
test is nonpositive is nonpositive at every point. -/
theorem continuous_nonpos_of_integral_smooth_mul_nonpos
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f : M → ℝ} (hf : Continuous f)
    (htest : ∀ φ : C^∞⟮I, M; ℝ⟯, (∀ y, 0 ≤ φ y) → (∫ y, φ y * f y ∂μ) ≤ 0) :
    ∀ x, f x ≤ 0 := by
  have hU : IsOpen {y | 0 < f y} := isOpen_lt continuous_const hf
  obtain ⟨φ, hsupp, hφ, hφpos⟩ := hU.exists_contMDiff_support_eq (n := (⊤ : ℕ∞)) I
  have hnonneg (y : M) : 0 ≤ φ y * f y := by
    by_cases hy : y ∈ support φ
    · have hp : 0 < f y := by simpa only [hsupp, mem_ofPred_eq] using hy
      exact mul_nonneg (hφpos y) hp.le
    · rw [notMem_support.mp hy, zero_mul]
  have hc := hφ.continuous.mul hf
  have hi := hc.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have hz : (∫ y, φ y * f y ∂μ) = 0 :=
    le_antisymm (htest ⟨φ, hφ⟩ hφpos) (integral_nonneg hnonneg)
  have hae := (integral_eq_zero_iff_of_nonneg hnonneg hi).mp hz
  have he := Measure.eq_of_ae_eq hae hc continuous_zero
  intro x
  by_contra hx
  have hfx : 0 < f x := lt_of_not_ge hx
  have hxφ : x ∈ support φ := by rw [hsupp]; exact hfx
  have hφx : 0 < φ x := lt_of_le_of_ne (hφpos x) (Ne.symm (mem_support.mp hxφ))
  have hz' := congrFun he x
  exact (mul_pos hφx hfx).ne' hz'

/-- Ordering all nonnegative smooth test integrals orders continuous
functions pointwise for an open-positive finite measure. -/
theorem continuous_le_of_integral_smooth_mul_le
    (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {f h : M → ℝ} (hf : Continuous f) (hh : Continuous h)
    (htest : ∀ φ : C^∞⟮I, M; ℝ⟯, (∀ y, 0 ≤ φ y) →
      (∫ y, φ y * f y ∂μ) ≤ ∫ y, φ y * h y ∂μ) : ∀ x, f x ≤ h x := by
  have he := continuous_nonpos_of_integral_smooth_mul_nonpos (I := I) μ (hf.sub hh)
    (fun φ hφ => by
      have hif : Integrable (fun y => φ y * f y) μ :=
        (φ.contMDiff.continuous.mul hf).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hih : Integrable (fun y => φ y * h y) μ :=
        (φ.contMDiff.continuous.mul hh).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      simp_rw [Pi.sub_apply, mul_sub]
      rw [integral_sub hif hih]
      exact sub_nonpos.mpr (htest φ hφ))
  exact fun x => sub_nonpos.mp (he x)

end RicciFlow.Analysis
