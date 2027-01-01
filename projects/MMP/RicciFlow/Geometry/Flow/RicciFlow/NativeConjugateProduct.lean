/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeWeakReference

/-! # The product class of a weakly continuous row -/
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

/-- A single product class realizes the weakly continuous path.
Any continuous version of a scalar pairing agrees at all times. -/
def nativeConjugateProductContract (μ : Measure X) : Prop :=
  IsFiniteMeasure μ → TopologicalSpace.SeparableSpace (Lp ℝ 2 μ) →
  ∀ (d C : ℝ) (v : ℝ → Lp ℝ 2 μ), 0 < d →
    (∀ r ∈ Icc 0 d, ‖v r‖ ^ 2 ≤ C) →
    (∀ f : Lp ℝ 2 μ, ContinuousOn (fun r => ⟪v r, f⟫_ℝ) (Icc 0 d)) →
    let τ := timeMeasure d
    MemLp v 2 τ ∧
    ∃ U : Lp ℝ 2 (τ.prod μ),
      (∀ᵐ r ∂τ, (fun x => U (r, x)) =ᵐ[μ] (v r : X → ℝ)) ∧
      ∀ (f : Lp ℝ 2 μ) (Z : ℝ → ℝ), ContinuousOn Z (Icc 0 d) →
        (∀ᵐ r ∂τ, Z r = ∫ x, U (r, x) * f x ∂μ) →
        ∀ r ∈ Icc 0 d, Z r = ⟪v r, f⟫_ℝ

open private real_l2_pair from RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator

/-- The exceptional times in the slice formula do not depend on the
test. Continuity of a pairing recovers it at both endpoints as well. -/
theorem native_conjugate_product (μ : Measure X) : nativeConjugateProductContract μ := by
  intro hμ hsep d C v hd hb hc τ
  let H := Lp ℝ 2 μ
  let F := fun t => InnerProductSpace.toDual ℝ H (v t)
  have hF : ∀ y : H, ContinuousOn (fun t => F t y) (Icc 0 d) := fun y => hc y
  have ha : AEStronglyMeasurable v τ := by
    simpa only [F, LinearIsometryEquiv.symm_apply_apply] using
      dualRepresentative_aestronglyMeasurable_of_apply_continuousOn F hF
  have hv : MemLp v 2 τ := by
    refine MemLp.of_bound ha (Real.sqrt C) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hb t ht)
  let U := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hv.toLp v)
  have hu : ∀ᵐ r ∂τ, (fun x => U (r, x)) =ᵐ[μ] (v r : X → ℝ) := by
    filter_upwards [Lp.uncurry_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hv.toLp v),
      hv.coeFn_toLp] with t ht he
    rw [← he]
    exact ht
  refine ⟨hv, U, hu, ?_⟩
  intro f Z hz he
  refine Measure.eqOn_Icc_of_ae_eq volume hd.ne ?_ hz (hc f)
  filter_upwards [hu, he] with r hr h
  rw [h, real_l2_pair]
  exact integral_congr_ae (hr.mono fun x hx => congrArg (· * f x) hx)

end DifferentialGeometry.PDE.RicciFlow
end
