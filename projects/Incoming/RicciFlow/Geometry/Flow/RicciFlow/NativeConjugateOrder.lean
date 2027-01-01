/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateTranspose
import RicciFlow.Geometry.Flow.RicciFlow.NativeLocalScalarRowLimit

/-! # Order from arbitrarily close majorants -/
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
variable {X : Type*} [MeasurableSpace X]

/-- The limit dominates the fixed candidate when arbitrarily accurate
L¹ approximations dominate it. A cap converts this to a square estimate. -/
def nativeDominatedErrorContract (μ : Measure X) : Prop :=
  ∀ (f k : X → ℝ) (A : ℝ), Integrable f μ → Integrable k μ → (∀ᵐ x ∂μ, 0 ≤ f x) →
    (∀ δ : ℝ, 0 < δ → ∃ g : X → ℝ, Integrable g μ ∧ (∀ᵐ x ∂μ, f x ≤ g x) ∧
      (∫ x, |k x - g x| ∂μ) ≤ δ * A) →
    (∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ k x) ∧
    ∀ H : ℝ, (∀ᵐ x ∂μ, k x ≤ H) →
      (∫ x, (k x - f x) ^ 2 ∂μ) ≤ H * ∫ x, |k x - f x| ∂μ


/-- Integrate the positive part before removing the approximation error.
No common exceptional set over the family of majorants is required. -/
theorem native_dominated_error (μ : Measure X) : nativeDominatedErrorContract μ := by
  intro f k A hf hk hp he
  let D := fun x => max (f x - k x) 0
  have hD : Integrable D μ := (hf.sub hk).pos_part
  have hn (x : X) : 0 ≤ D x := le_max_right _ _
  have h₀ : Tendsto (fun δ : ℝ => δ * A) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using h.mul_const A
  have hi : (∫ x, D x ∂μ) ≤ 0 := by
    apply ge_of_tendsto h₀
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨g, hg, hfg, h⟩ := he δ hδ
    refine (integral_mono_ae hD (hk.sub hg).abs ?_).trans h
    filter_upwards [hfg] with x hx
    have h' := neg_le_abs (k x - g x)
    rw [neg_sub] at h'
    exact max_le ((sub_le_sub_right hx _).trans h') (abs_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hn) hD).mp
    (le_antisymm hi (integral_nonneg hn))
  have hle : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ k x := by
    filter_upwards [hz, hp] with x hx hx'
    exact ⟨hx', sub_nonpos.mp ((le_max_left _ _).trans_eq hx)⟩
  refine ⟨hle, ?_⟩
  intro H hH
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((hk.sub hf).abs.const_mul H) ?_
  filter_upwards [hle, hH] with x hx hx'
  change (k x - f x) ^ 2 ≤ H * |k x - f x|
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2), sq]
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ hx.1).trans hx') (sub_nonneg.mpr hx.2)

end DifferentialGeometry.PDE.RicciFlow
end
