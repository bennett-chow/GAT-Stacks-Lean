/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.SmoothMeasureExt
import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! Uniqueness of native locally finite Jordan measures from compact smooth tests. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace MeasureTheory.Measure
variable {X : Type*} [MeasurableSpace X]

/-- A summand singular to the dominated measure can be removed from a positive
measure inequality, without finite-total-mass assumptions. -/
theorem le_of_le_add_of_mutuallySingular {μ ν ρ : Measure X}
    (h : μ ≤ ν + ρ) (hs : μ ⟂ₘ ρ) : μ ≤ ν := by
  obtain ⟨S, hS, hμS, hρSc⟩ := hs
  have hμ : μ.restrict Sᶜ = μ := by
    have hh := Measure.restrict_add_restrict_compl (μ := μ) hS
    rw [Measure.restrict_eq_zero.mpr hμS, zero_add] at hh
    exact hh
  have hh := Measure.restrict_mono (s := Sᶜ) (s' := Sᶜ) Subset.rfl h
  rw [hμ, Measure.restrict_add, Measure.restrict_eq_zero.mpr hρSc, add_zero] at hh
  exact hh.trans Measure.restrict_le_self

/-- A balanced identity determines both mutually singular positive components. -/
theorem eq_pair_of_add_eq_add_of_mutuallySingular {P N P' N' : Measure X}
    (hPN : P ⟂ₘ N) (hPN' : P' ⟂ₘ N') (h : P + N' = P' + N) :
    P = P' ∧ N = N' := by
  have hP : P ≤ P' := le_of_le_add_of_mutuallySingular
    (by rw [← h]; exact Measure.le_add_right le_rfl) hPN
  have hP' : P' ≤ P := le_of_le_add_of_mutuallySingular
    (by rw [h]; exact Measure.le_add_right le_rfl) hPN'
  have hN : N ≤ N' := le_of_le_add_of_mutuallySingular
    (by rw [add_comm N' P, h]; exact Measure.le_add_left le_rfl) hPN.symm
  have hN' : N' ≤ N := le_of_le_add_of_mutuallySingular
    (by rw [add_comm N P', ← h]; exact Measure.le_add_left le_rfl) hPN'.symm
  exact ⟨le_antisymm hP hP', le_antisymm hN hN'⟩
end MeasureTheory.Measure

namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two native locally finite Jordan pairs with the same compact smooth tests
are equal. Thus the whole-domain Laplacian pair is independent of its construction. -/
theorem jordan_measures_eq_of_integral_eq_smooth_compact
    {P N P' N' : Measure M} [P.Regular] [N.Regular] [P'.Regular] [N'.Regular]
    (hPN : P ⟂ₘ N) (hPN' : P' ⟂ₘ N')
    (h : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, φ x ∂P) - (∫ x, φ x ∂N) =
        (∫ x, φ x ∂P') - ∫ x, φ x ∂N') : P = P' ∧ N = N' := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hregular (μ ν : Measure M) [μ.Regular] [ν.Regular] : (μ + ν).Regular := by
    let : IsFiniteMeasureOnCompacts (μ + ν) := ⟨fun K hK => by
      rw [Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
    infer_instance
  let : (P + N').Regular := hregular P N'
  let : (P' + N).Regular := hregular P' N
  apply Measure.eq_pair_of_add_eq_add_of_mutuallySingular hPN hPN'
  apply measure_eq_of_integral_eq_smooth_compact (I := I)
  intro φ hφ
  rw [integral_add_measure (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ),
    integral_add_measure (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)]
  have hh := h φ hφ
  linarith
end DifferentialGeometry
