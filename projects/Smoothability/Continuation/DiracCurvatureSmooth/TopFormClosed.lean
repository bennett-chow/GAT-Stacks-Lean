module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! Forms in or above the top degree have zero exterior derivative. -/
public section
noncomputable section
open scoped Manifold ContDiff
namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

omit [IsManifold I 1 M] in
/-- The exterior derivative vanishes in and above the dimension, without any regularity
assumption on the rough form. This includes dimension zero and arbitrary fixed coefficients. -/
theorem mextDeriv_eq_zero_of_finrank_le (φ : RoughForm I M F k)
    (hk : Module.finrank ℝ E ≤ k) : mextDeriv φ = 0 := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  apply ((mextDeriv φ x).toAlternatingMap.map_linearDependent v)
  intro hv
  have hc := hv.fintype_card_le_finrank
  change Fintype.card (Fin (k + 1)) ≤ Module.finrank ℝ E at hc
  simp only [Fintype.card_fin] at hc
  omega

/-- Every smooth form in or above the dimension is closed, including top degree zero. -/
theorem SmoothForm.isClosed_of_finrank_le (φ : SmoothForm I M F k)
    (hk : Module.finrank ℝ E ≤ k) : φ.IsClosed := by
  rw [SmoothForm.isClosed_def]
  exact mextDeriv_eq_zero_of_finrank_le φ.1 hk

end TauCeti
