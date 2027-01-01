/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeightedVariance

/-! # Mass in the central square of the two coordinates -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- The central square is fixed before choosing any profile parameters. -/
def nativeBoxMassContract : Prop :=
  ∀ {U : Type*} [MeasurableSpace U] (ν : Measure U), IsProbabilityMeasure ν →
    ∀ X Y : U → ℝ, Measurable X → Measurable Y →
    Integrable (fun x => X x ^ 2) ν → Integrable (fun x => Y x ^ 2) ν →
    (∫ x, X x ^ 2 ∂ν) + (∫ x, Y x ^ 2 ∂ν) ≤ 8 →
    1 / 2 ≤ ν.real {x | |X x| ≤ 4 ∧ |Y x| ≤ 4}

/-- Outside the central square the sum of the two squares is at least
sixteen. One integral controls the whole complement. -/
theorem native_box_mass : nativeBoxMassContract := by
  intro U _ ν hν X Y hx hy hi hj hb
  let A := {x | |X x| ≤ 4 ∧ |Y x| ≤ 4}
  have ha : MeasurableSet A :=
    (measurableSet_le hx.abs measurable_const).inter (measurableSet_le hy.abs measurable_const)
  have hle (x) : Aᶜ.indicator (fun _ => (16 : ℝ)) x ≤ X x ^ 2 + Y x ^ 2 := by
    by_cases h : x ∈ Aᶜ
    · rw [indicator_of_mem h]
      have hn : ¬ (|X x| ≤ 4 ∧ |Y x| ≤ 4) := h
      by_cases hx' : |X x| ≤ 4
      · have h₁ : 4 < |Y x| := lt_of_not_ge (fun h₂ => hn ⟨hx', h₂⟩)
        nlinarith only [sq_nonneg (X x), sq_abs (Y x), h₁]
      · have h₁ := lt_of_not_ge hx'
        nlinarith only [sq_nonneg (Y x), sq_abs (X x), h₁]
    rw [indicator_of_notMem h]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh : (∫ x, Aᶜ.indicator (fun _ => (16 : ℝ)) x ∂ν) ≤
      ∫ x, X x ^ 2 + Y x ^ 2 ∂ν :=
    integral_mono ((integrable_const _).indicator ha.compl) (hi.add hj) hle
  rw [integral_indicator_const _ ha.compl, smul_eq_mul, integral_add hi hj] at hh
  have ht := measureReal_add_measureReal_compl (μ := ν) ha
  rw [probReal_univ] at ht
  change 1 / 2 ≤ ν.real A
  linarith only [hh, ht, hb]

end DifferentialGeometry.PDE.RicciFlow
end
