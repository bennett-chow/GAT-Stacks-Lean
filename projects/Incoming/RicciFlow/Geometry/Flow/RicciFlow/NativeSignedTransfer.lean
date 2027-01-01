/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePlaneBounds

/-! # Integration with a single signed majorant -/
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

/-- Only the full compact flux, the signed majorant and the error
product require integrability. The constant C is kept off the error scale. -/
def nativeSignedTransferContract : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω), IsProbabilityMeasure ν →
    ∀ (G J e F : Ω → ℝ) (C A loss δ : ℝ), 1 ≤ C → C ≤ A → 0 ≤ loss →
      Integrable G ν → (∫ x, G x ∂ν) = 0 → Integrable J ν →
      Integrable (fun x => e x * F x) ν → (∫ x, e x * F x ∂ν) ≤ δ →
      (∀ᵐ x ∂ν, 0 ≤ e x ∧ 1 ≤ F x ∧ ∃ a m p r : ℝ,
        0 ≤ a ∧ a ≤ C ∧ 1 - m ≤ e x ∧ p - r ≤ J x ∧
        G x ≤ a * ((1 - m) / 2 + loss) + p - r + 11 * (A ^ 2 * e x * F x)) →
      0 ≤ C * loss + (∫ x, J x ∂ν) + 12 * A ^ 2 * δ

/-- The unit deficit costs at most one extra copy of the product.
The larger constant is used only in terms with vanishing integral. -/
theorem native_signed_transfer : nativeSignedTransferContract := by
  intro Ω _ ν hν G J e F C A loss δ hC hA hl hg hg0 hj hi hd h
  have ha : 1 ≤ A := hC.trans hA
  have hb : C ≤ A ^ 2 := hA.trans (by nlinarith only [ha])
  have hm : G ≤ᵐ[ν] fun x => C * loss + J x + 12 * A ^ 2 * (e x * F x) := by
    filter_upwards [h] with x hx
    obtain ⟨he, hf, a, m, p, r, ha0, hac, hd', hp, hu⟩ := hx
    have h₁ := mul_le_mul_of_nonneg_right hac hl
    have h₂ := mul_le_mul_of_nonneg_left hd' ha0
    have h₃ := mul_le_mul_of_nonneg_right (hac.trans hb) he
    have h₄ := mul_le_mul_of_nonneg_left hf (mul_nonneg (sq_nonneg A) he)
    change G x ≤ _
    linarith only [hu, hp, h₁, h₂, h₃, h₄, mul_nonneg ha0 he]
  have hk : Integrable (fun x => C * loss + J x) ν := (integrable_const _).add hj
  have hr := hi.const_mul (12 * A ^ 2)
  have ht := integral_mono_ae hg (show Integrable
    (fun x => C * loss + J x + 12 * A ^ 2 * (e x * F x)) ν from hk.add hr) hm
  rw [hg0, integral_add hk hr, integral_add (integrable_const _) hj,
    integral_const, probReal_univ, one_smul, integral_const_mul] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd (by positivity)))

end DifferentialGeometry.PDE.RicciFlow
end
