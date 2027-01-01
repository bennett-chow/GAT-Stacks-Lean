/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Analysis.FirstOrderGraphMollification
public import Smoothability.Analysis.CompactCoefficientExtension

/-! # Transport of a genuine global weak equation through compact coefficient extension -/
public section
noncomputable section
namespace Smoothability.WeakEquationCoefficientCongruence

open MeasureTheory Filter Set FirstOrderGraphMollification
open scoped ContDiff

variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

theorem weakEquation_of_agree_on_support (μ : Measure E)
    {a a' : ι → E → V →L[ℝ] W} {b b' : E → V →L[ℝ] W}
    {v : ι → E} {u : E → V} {f : E → W} {K : Set E}
    (hw : WeakEquation μ a b v u f)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0)
    (ha : ∀ x ∈ K, ∀ j, a' j x = a j x)
    (hDa : ∀ x ∈ K, ∀ j, fderiv ℝ (a' j) x = fderiv ℝ (a j) x)
    (hb : ∀ x ∈ K, b' x = b x) :
    WeakEquation μ a' b' v u f := by
  intro φ hφ hφc
  have hprincipal (j : ι) :
      (∫ x, fderiv ℝ φ x (v j) • a' j x (u x) ∂μ) =
        ∫ x, fderiv ℝ φ x (v j) • a j x (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [ha x hxK j]
    · simp only [hx hxK, map_zero, smul_zero]
  have hderivative (j : ι) :
      (∫ x, φ x • (fderiv ℝ (a' j) x (v j)) (u x) ∂μ) =
        ∫ x, φ x • (fderiv ℝ (a j) x (v j)) (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [hDa x hxK j]
    · simp only [hx hxK, map_zero, smul_zero]
  have hzeroth : (∫ x, φ x • b' x (u x) ∂μ) = ∫ x, φ x • b x (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · rw [hb x hxK]
    · simp only [hx hxK, map_zero, smul_zero]
  simp_rw [hprincipal, hderivative, hzeroth]
  exact hw φ hφ hφc

end Smoothability.WeakEquationCoefficientCongruence

namespace Smoothability.WeakEquationCoefficientCongruence
open MeasureTheory Filter Set FirstOrderGraphMollification CoefficientExtension
open scoped ContDiff
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

/-- A single cutoff extension preserves the already global compact-test equation.
Value and derivative agreement near the genuine input support are derived. -/
theorem weakEquation_compactExtension (μ : Measure E)
    {a : ι → E → V →L[ℝ] W} {b : E → V →L[ℝ] W}
    {v : ι → E} {u : E → V} {f : E → W} {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hu : ∀ᵐ x ∂μ, x ∉ K → u x = 0) (hw : WeakEquation μ a b v u f) :
    WeakEquation μ (fun j => compactExtension hK hΩ hKΩ (a j))
      (compactExtension hK hΩ hKΩ b) v u f := by
  apply weakEquation_of_agree_on_support μ hw hu
  · intro x hx j
    exact ((compactExtension_family_eventuallyEq hK hΩ hKΩ a).self_of_nhdsSet x hx j).1
  · intro x hx j
    exact ((compactExtension_family_eventuallyEq hK hΩ hKΩ a).self_of_nhdsSet x hx j).2
  · intro x hx
    exact (compactExtension_eventuallyEq hK hΩ hKΩ b).self_of_nhdsSet hx

end Smoothability.WeakEquationCoefficientCongruence
