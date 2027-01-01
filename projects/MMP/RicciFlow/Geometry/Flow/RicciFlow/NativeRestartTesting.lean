/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointDivergence

/-! # Determine the pairing at a smooth restart by compact tests -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- A signed functional agrees at a smooth L² source if its errors
against compact sources obey a uniform square estimate. -/
def nativeRestartTestingContract (ν : Measure M) : Prop :=
  ∀ (F : M → ℝ) (u : Sc), Measurable F → Integrable (fun x => F x ^ 2) ν →
    Integrable (fun x => u x ^ 2) ν →
    (∃ χ : ℕ → Sc, (∀ j, HasCompactSupport (χ j)) ∧
      (∀ j x, χ j x ∈ Icc 0 1) ∧ (∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))) →
    ∀ q m y : ℝ, 0 < q →
    (∀ h : Sc, HasCompactSupport h →
      2 * q * (y + ∫ x, h x * F x ∂ν) ^ 2 ≤ m * ∫ x, (u x - h x) ^ 2 ∂ν) →
    Integrable (fun x => u x * F x) ν ∧ y = -(∫ x, u x * F x ∂ν)

omit [I.Boundaryless] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [T2Space M] in
/-- Approximate only the scalar restart. The divergence is fixed in
the weighted space and the positive lag is fixed before the limit. -/
theorem native_restart_testing (ν : Measure M) :
    nativeRestartTestingContract (I := I) ν := by
  intro F u hF hiF hiu hχ q m y hq hb
  obtain ⟨χ, hs, hr, ht⟩ := hχ
  let h : ℕ → Sc := fun j => ⟨_, (χ j).contMDiff.mul u.contMDiff⟩
  have hc (j) : HasCompactSupport (h j) := (hs j).mul_right
  have hi : Integrable (fun x => u x * F x) ν :=
    MemLp.integrable_mul
      ((memLp_two_iff_integrable_sq u.contMDiff.continuous.aestronglyMeasurable).mpr hiu)
      ((memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hiF)
  have hp : Tendsto (fun j => ∫ x, h j x * F x ∂ν) atTop (𝓝 (∫ x, u x * F x ∂ν)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u x * F x‖)
      (fun j => ((h j).contMDiff.continuous.measurable.mul hF).aestronglyMeasurable) hi.norm
    · intro j
      filter_upwards [] with x
      change ‖χ j x * u x * F x‖ ≤ _
      rw [mul_assoc, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hr j x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hr j x).2
    filter_upwards [] with x
    change Tendsto (fun j => χ j x * u x * F x) atTop _
    simpa only [one_mul] using ((ht x).mul_const (u x)).mul_const (F x)
  have he : Tendsto (fun j => ∫ x, (u x - h j x) ^ 2 ∂ν) atTop (𝓝 0) := by
    have hz : (0 : ℝ) = ∫ _ : M, (0 : ℝ) ∂ν := (integral_zero _ _).symm
    conv_rhs => rw [hz]
    apply tendsto_integral_of_dominated_convergence (fun x => u x ^ 2)
      (fun j => ((u.contMDiff.continuous.sub (h j).contMDiff.continuous).pow
        2).aestronglyMeasurable) hiu
    · intro j
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change (u x - χ j x * u x) ^ 2 ≤ _
      rw [← one_sub_mul, mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (sub_nonneg.mpr (hr j x).2) (sub_le_self _ (hr j x).1))
    filter_upwards [] with x
    change Tendsto (fun j => (u x - χ j x * u x) ^ 2) atTop (𝓝 0)
    simpa only [one_mul, sub_self, zero_pow (by decide : 2 ≠ 0)] using
      ((tendsto_const_nhds (x := u x)).sub ((ht x).mul_const (u x))).pow 2
  have hl := le_of_tendsto_of_tendsto' (((hp.const_add y).pow 2).const_mul (2 * q))
    (he.const_mul m) (fun j => hb (h j) (hc j))
  rw [mul_zero] at hl
  have hz := nonpos_of_mul_nonpos_right hl (mul_pos two_pos hq)
  exact ⟨hi, eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (hz.antisymm (sq_nonneg _)))⟩

end DifferentialGeometry.PDE.RicciFlow
end
