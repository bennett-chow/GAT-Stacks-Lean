/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Regular measure mass recovered from smooth tests inside an open set. -/
noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Uniform bounds against smooth compact tests between zero and one control
regular-measure mass on an open set, even when its total mass is infinite. -/
theorem measure_open_le_of_smooth_test_integral_le
    {ν : Measure M} [ν.Regular] {A : Set M} (hA : IsOpen A) {C : ℝ}
    (hbound : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ A → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
        (∫ x, φ x ∂ν) ≤ C) :
    ν A ≤ ENNReal.ofReal C := by
  rw [hA.measure_eq_iSup_isCompact ν]
  refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
  obtain ⟨φ, hφ, hφc, hφone, hφA, hφ01⟩ := Analysis.exists_mfd_bump (I := I) hK hA hKA
  have h0 (x : M) : 0 ≤ φ x := (hφ01 (mem_range_self x)).1
  have h1 (x : M) : φ x ≤ 1 := (hφ01 (mem_range_self x)).2
  have hK1 (x : M) (hx : x ∈ K) : 1 ≤ φ x := by
    have hh := hφone.filter_mono (nhds_le_nhdsSet hx)
    exact le_of_eq ((Filter.EventuallyEq.eq_of_nhds hh).symm)
  exact (hφ.continuous.integrable_of_hasCompactSupport hφc).measure_le_integral
    (Eventually.of_forall h0) hK1 |>.trans (ENNReal.ofReal_le_ofReal
      (hbound ⟨φ, hφ⟩ hφc hφA h0 h1))

end DifferentialGeometry
