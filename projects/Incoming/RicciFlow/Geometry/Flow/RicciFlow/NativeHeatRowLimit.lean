/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowDifference

/-! # Scalar heat moments and limits of evaluations -/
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
variable {U : Type*} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]

/-- All fixed-lag physical bounds, formulated without a smooth structure
on the regular target or its completion. -/
def nativeHeatRowFamily (μ : Measure U) {G X : Type*} [MetricSpace X]
    (i : G → X) (K q : ℝ) (P : G → (U →ᵇ ℝ) → ℝ) (k : X → Lp ℝ 2 μ) : Prop :=
  (∀ z, (∀ᵐ x ∂μ, 0 ≤ k z x ∧ k z x ≤ K) ∧
    (∫ x, k z x ∂μ) = 1 ∧ ‖k z‖ ^ 2 ≤ K) ∧
  (∀ f : U →ᵇ ℝ,
    let F := fun z => ∫ x, k z x * f x ∂μ
    Continuous F ∧ (∀ y, F (i y) = P y f) ∧
      ∀ c : ℝ, 0 ≤ c → (∀ x y, |P x f - P y f| ≤ c * dist (i x) (i y)) →
        ∀ x y, |F x - F y| ≤ c * dist x y) ∧
  ∀ y z, (∫ x, |k y x - k z x| ∂μ) ≤ dist y z / Real.sqrt (2 * q) ∧
    ‖k y - k z‖ ^ 2 ≤ K * dist y z ^ 2 / (2 * q)

/-- Jensen and both moment bounds follow from positivity and the
integral bound on nonnegative data. -/
def nativeHeatMomentContract (μ : Measure U) [IsFiniteMeasure μ] : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∀ L : (U →ᵇ ℝ) →ₗ[ℝ] ℝ, nativeHeatFunctional μ K L →
    ∀ f, L f ^ 2 ≤ L (f * f) ∧ |L f| ≤ ‖f‖ ∧ L (f * f) ≤ ‖f‖ ^ 2 ∧
      L (f * f) ≤ (Real.sqrt K * ‖BoundedContinuousFunction.toLp 2 μ ℝ f‖) ^ 2

/-- A pointwise trace inherits linearity, exact conservation, positivity
and the limiting smoothing cap. -/
def nativeHeatLimitContract (μ : Measure U) : Prop :=
  ∀ (T : ℝ) (A : ℝ → ℝ) (K : ℝ), Tendsto A (𝓝[<] T) (𝓝 K) →
    ∀ (L : ℝ → (U →ᵇ ℝ) →ₗ[ℝ] ℝ), (∀ᶠ r in 𝓝[<] T, nativeHeatFunctional μ (A r) (L r)) →
      ∀ F : (U →ᵇ ℝ) → ℝ, (∀ f, Tendsto (fun r => L r f) (𝓝[<] T) (𝓝 (F f))) →
        ∃ P : (U →ᵇ ℝ) →ₗ[ℝ] ℝ, nativeHeatFunctional μ K P ∧ ∀ f, P f = F f

open private test_square testMap from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalRow

/-- The same positive evaluation controls its two moments. -/
theorem native_heat_moment (μ : Measure U) [IsFiniteMeasure μ] :
    nativeHeatMomentContract μ := by
  intro K hK L h f
  have h0 := (h.2 (f * f - (2 * L f) • f + (L f ^ 2) • 1) (by
    intro x
    change 0 ≤ f x * f x - (2 * L f) * f x + L f ^ 2 * 1
    nlinarith only [sq_nonneg (f x - L f)])).1
  rw [map_add, map_sub, map_smul, map_smul, h.1, smul_eq_mul, smul_eq_mul] at h0
  have hj : L f ^ 2 ≤ L (f * f) := by linarith only [h0]
  have hs : L (f * f) ≤ ‖f‖ ^ 2 := by
    have hn := (h.2 ((‖f‖ ^ 2) • 1 - f * f) (by
      intro x
      change 0 ≤ ‖f‖ ^ 2 * 1 - f x * f x
      rw [mul_one, ← sq, ← sq_abs (f x)]
      exact sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) (f.norm_coe_le_norm x) 2))).1
    rw [map_sub, map_smul, h.1, smul_eq_mul, mul_one] at hn
    exact sub_nonneg.mp hn
  refine ⟨hj, abs_le_of_sq_le_sq (hj.trans hs) (norm_nonneg _), hs, ?_⟩
  rw [mul_pow, Real.sq_sqrt hK]
  change L (f * f) ≤ K * ‖testMap μ f‖ ^ 2
  rw [test_square]
  exact (h.2 (f * f) fun x => mul_self_nonneg (f x)).2

omit [BorelSpace U] in
/-- One functional on the full test space determined by scalar limits. -/
theorem native_heat_limit (μ : Measure U) : nativeHeatLimitContract μ := by
  intro T A K hA L hL F hf
  let P : (U →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := F
      map_add' := fun f g => tendsto_nhds_unique_of_eventuallyEq
        (hf (f + g)) ((hf f).add (hf g)) (Eventually.of_forall fun r => map_add (L r) f g)
      map_smul' := fun c f => tendsto_nhds_unique_of_eventuallyEq
        (hf (c • f)) ((hf f).const_mul c) (Eventually.of_forall fun r => map_smul (L r) c f) }
  refine ⟨P, ⟨?_, ?_⟩, fun _ => rfl⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (hf 1) tendsto_const_nhds
      (hL.mono fun _ hr => hr.1)
  intro f h
  exact ⟨ge_of_tendsto (hf f) (hL.mono fun _ hr => (hr.2 f h).1),
    le_of_tendsto_of_tendsto (hf f) (hA.mul_const (∫ x, f x ∂μ))
      (hL.mono fun _ hr => (hr.2 f h).2)⟩

end DifferentialGeometry.PDE.RicciFlow
end
