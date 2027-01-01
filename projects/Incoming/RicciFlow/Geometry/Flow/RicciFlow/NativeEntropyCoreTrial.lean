/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFisherPoleLimit

/-! # Compact near minimizers of the initial entropy -/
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

/-- Approximation of the initial scalar functional only. No heat
equation on the logarithm, or integrability of its Hessian, is assumed. -/
def nativeEntropyCoreTrialContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ (ρ : Sc) (K q ε : ℝ) (U : Set M), (∀ x, 0 < ρ x) → (∀ x, ρ x ≤ K) →
    0 < q → 0 < ε →
    ∀ (χ : ℕ → Sc) (a : ℕ → ℝ),
    (∀ j, HasCompactSupport (χ j) ∧ tsupport (⇑(χ j)) ⊆ U ∧ ∀ x, χ j x ∈ Icc 0 1) →
    (∀ᵐ x ∂μ, Tendsto (fun j => χ j x) atTop (𝓝 1)) → Tendsto a atTop (𝓝 0) →
    (∀ j, Integrable (normGradSqFun g (χ j)) μ ∧
      (∫ x, normGradSqFun g (χ j) x ∂μ) ≤ a j) →
    ∃ v : Sc, HasCompactSupport v ∧ tsupport (⇑v) ⊆ U ∧
      (∫ x, ρ x * normGradSqFun g v x ∂μ) + 2 * q * (∫ x, ρ x * ΔG g v x ∂μ) <
        -(q ^ 2 * ∫ x, rowFisherDensity g ρ x ∂μ) + ε

/-- A strict gap for all compact trials would improve the upper
bound in the logarithmic test below the Fisher integral itself. -/
theorem native_entropy_core_trial (g : SmoothRiemannianMetric I M) :
    nativeEntropyCoreTrialContract g := by
  unfold nativeEntropyCoreTrialContract
  intro μ ρ K q ε U hp hK hq hε χ a hs ht ha he
  let L := ∫ x, rowFisherDensity g ρ x ∂μ
  by_contra hn
  push Not at hn
  have hv : nativeFisherTestBound g ρ U (0 / (2 * q) - (ε / q ^ 2 - L)) := by
    refine native_fisher_variation g ρ U q 0 (ε / q ^ 2 - L) hq ?_
    intro v hv hu
    have h := hn v hv hu
    have hc : q ^ 2 * (ε / q ^ 2 - L) = ε - q ^ 2 * L := by
      rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero 2 hq.ne')]
    rw [hc]
    unfold L
    linarith only [h]
  have hle : L ≤ 0 / (2 * q) - (ε / q ^ 2 - L) :=
    (native_log_fisher_test g ρ K _ U hp hK hv χ a hs ht ha he).2
  rw [zero_div] at hle
  linarith only [hle, div_pos hε (pow_pos hq 2)]

end DifferentialGeometry.PDE.RicciFlow
end
