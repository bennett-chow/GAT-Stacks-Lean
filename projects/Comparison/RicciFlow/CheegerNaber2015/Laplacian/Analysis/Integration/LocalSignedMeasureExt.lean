/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Integration.LocalMeasureExt
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Operations

/-! Local uniqueness of actual signed measures from smooth compact tests. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual finite signed measures agreeing on all smooth compact tests in an
open set have equal native restrictions there. -/
theorem signedMeasure_restrict_eq_of_integral_eq_smooth_supported
    {σ τ : SignedMeasure M} {U : Set M} (hU : IsOpen U)
    (h : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U → (∫ᵛ x, φ x ∂<•σ) = ∫ᵛ x, φ x ∂<•τ) :
    σ.restrict U = τ.restrict U := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hid (s : SignedMeasure M) (φ : C^∞⟮I, M; ℝ⟯)
      (hφ : HasCompactSupport (φ : M → ℝ)) :
      (∫ᵛ x, φ x ∂<•s) =
        (∫ x, φ x ∂s.toJordanDecomposition.posPart) -
          ∫ x, φ x ∂s.toJordanDecomposition.negPart := by
    have hp : s.toJordanDecomposition.posPart.toSignedMeasure.Integrable (φ : M → ℝ) := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
        φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ
          (μ := s.toJordanDecomposition.posPart)
    have hn : s.toJordanDecomposition.negPart.toSignedMeasure.Integrable (φ : M → ℝ) := by
      simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using
        φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ
          (μ := s.toJordanDecomposition.negPart)
    conv_lhs => rw [← s.toSignedMeasure_toJordanDecomposition,
      JordanDecomposition.toSignedMeasure]
    rw [VectorMeasure.integral_sub_vectorMeasure hp hn,
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  have heq : (σ.toJordanDecomposition.posPart + τ.toJordanDecomposition.negPart).restrict U =
      (τ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart).restrict U := by
    apply restrict_eq_of_integral_eq_smooth_supported (I := I) hU
    intro φ hφ hs
    rw [integral_add_measure
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ),
      integral_add_measure
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)
      (φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ)]
    have hh := h φ hφ hs
    rw [hid σ φ hφ, hid τ φ hφ] at hh
    linarith
  have hs := Measure.toSignedMeasure_congr heq
  simp only [Measure.restrict_add, Measure.toSignedMeasure_add,
    ← VectorMeasure.restrict_toSignedMeasure hU.measurableSet] at hs
  conv_lhs => rw [← σ.toSignedMeasure_toJordanDecomposition,
    JordanDecomposition.toSignedMeasure]
  conv_rhs => rw [← τ.toSignedMeasure_toJordanDecomposition,
    JordanDecomposition.toSignedMeasure]
  rw [VectorMeasure.restrict_sub, VectorMeasure.restrict_sub]
  exact sub_eq_sub_iff_add_eq_add.mpr hs
end DifferentialGeometry
