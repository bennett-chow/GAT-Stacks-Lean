/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSquareRadius

/-! # A smooth probability majorant of a continuous density -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- A factor of two suffices even if the weight is only continuous.
The probability is taken with respect to the reference measure. -/
def nativeSquareDensityContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] (w : M → ℝ), Continuous w →
    (∀ x, 0 ≤ w x) → 0 < (∫ x, w x ∂μ) →
    ∃ F : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, (∀ x, 0 < F x) ∧ (∫ x, F x ∂μ) = 1 ∧
      ∀ x, w x ≤ 2 * (∫ y, w y ∂μ) * F x

/-- Approximate with error strictly less than half the mass
and add that same margin. Normalizing the smooth majorant
loses at most a factor of two. -/
theorem native_square_density : nativeSquareDensityContract := by
  intro E _ _ _ M _ _ _ _ _ _ _ μ _ w hw hw₀ hx
  let X := ∫ x, w x ∂μ
  have hX : 0 < X := hx
  obtain ⟨u, hu, _⟩ := hw.exists_contMDiff_approx 𝓘(ℝ, E) ⊤
    (continuous_const (y := X / 2)) (fun _ => by positivity)
  let v : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x => u x + X / 2, u.contMDiff.add contMDiff_const⟩
  have hv (x) : w x < v x ∧ v x ≤ w x + X := by
    have he := abs_lt.mp (show |u x - w x| < X / 2 by simpa only [Real.dist_eq] using hu x)
    change w x < u x + X / 2 ∧ u x + X / 2 ≤ w x + X
    constructor <;> linarith only [he.1, he.2]
  have hi : Integrable w μ :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace w)
  have hj : Integrable v μ := v.contMDiff.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  let Z := ∫ x, v x ∂μ
  have hZ : 0 < Z := hx.trans_le (integral_mono hi hj fun x => (hv x).1.le)
  have hZ' : Z ≤ 2 * X := by
    refine (integral_mono hj (hi.add (integrable_const X)) (fun x => (hv x).2)).trans ?_
    rw [integral_add' hi (integrable_const X), integral_const, probReal_univ, one_smul]
    exact (two_mul X).symm.le
  let F : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨fun x => Z⁻¹ * v x, contMDiff_const.mul v.contMDiff⟩
  have hF (x) : 0 < F x := mul_pos (inv_pos.mpr hZ) ((hw₀ x).trans_lt (hv x).1)
  refine ⟨F, hF, ?_, ?_⟩
  · change (∫ x, Z⁻¹ * v x ∂μ) = 1
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZ.ne'
  · intro x
    have he : Z * F x = v x := mul_inv_cancel_left₀ hZ.ne' _
    exact (hv x).1.le.trans (he.symm.le.trans (mul_le_mul_of_nonneg_right hZ' (hF x).le))

end DifferentialGeometry.PDE.RicciFlow
end
