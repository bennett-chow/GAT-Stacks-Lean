/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocallyFiniteJordanUniqueness
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalMeasureExt
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-! Local comparison of whole-domain Jordan pairs and finite cutoff measures. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Local compact smooth tests determine the restrictions of both native
Jordan components to the original open set. -/
theorem jordan_measures_restrict_eq_of_integral_eq_smooth_supported
    {P N P' N' : Measure M} [P.Regular] [N.Regular] [P'.Regular] [N'.Regular]
    (hPN : P ⟂ₘ N) (hPN' : P' ⟂ₘ N')
    {U : Set M} (hU : IsOpen U)
    (h : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, φ x ∂P) - (∫ x, φ x ∂N) =
        (∫ x, φ x ∂P') - ∫ x, φ x ∂N') :
    P.restrict U = P'.restrict U ∧ N.restrict U = N'.restrict U := by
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
  apply Measure.eq_pair_of_add_eq_add_of_mutuallySingular
    (hPN.mono Measure.restrict_le_self Measure.restrict_le_self)
    (hPN'.mono Measure.restrict_le_self Measure.restrict_le_self)
  rw [← Measure.restrict_add, ← Measure.restrict_add]
  apply restrict_eq_of_integral_eq_smooth_supported (I := I) hU
  intro φ hφ hs
  rw [integral_add_measure (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ),
    integral_add_measure (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)]
  have hh := h φ hφ hs
  linarith
/-- The sum of the entire-domain Jordan measures agrees with the native
variation of any finite signed representative having the same local tests. -/
theorem jordan_sum_restrict_eq_signed_variation_of_integral_eq
    {P N : Measure M} [P.Regular] [N.Regular] (hPN : P ⟂ₘ N)
    {σ : SignedMeasure M} {U : Set M} (hU : IsOpen U)
    (h : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, φ x ∂P) - (∫ x, φ x ∂N) = ∫ᵛ x, φ x ∂<•σ) :
    (P + N).restrict U = σ.variation.restrict U := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hid (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ)) :
      (∫ᵛ x, φ x ∂<•σ) =
        (∫ x, φ x ∂σ.toJordanDecomposition.posPart) -
          ∫ x, φ x ∂σ.toJordanDecomposition.negPart := by
    have hp : σ.toJordanDecomposition.posPart.toSignedMeasure.Integrable (φ : M → ℝ) := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
        φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ
          (μ := σ.toJordanDecomposition.posPart)
    have hn : σ.toJordanDecomposition.negPart.toSignedMeasure.Integrable (φ : M → ℝ) := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
        φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ
          (μ := σ.toJordanDecomposition.negPart)
    conv_lhs => rw [← σ.toSignedMeasure_toJordanDecomposition,
      JordanDecomposition.toSignedMeasure]
    rw [VectorMeasure.integral_sub_vectorMeasure hp hn,
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  obtain ⟨hp, hn⟩ := jordan_measures_restrict_eq_of_integral_eq_smooth_supported
    (I := I) hPN σ.toJordanDecomposition.mutuallySingular hU
    (fun φ hφ hs => (h φ hφ hs).trans (hid φ hφ))
  rw [Measure.restrict_add, hp, hn, ← Measure.restrict_add]
  exact congrArg (fun μ : Measure M => μ.restrict U) σ.totalVariation_eq_variation

end DifferentialGeometry
