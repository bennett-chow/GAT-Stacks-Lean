/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowDifference
import OriginalPhysicalRowSources

/-! # Moving the pole on the same completed family -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every regular test estimate at one gap gives the full physical
variation and Hilbert bounds at arbitrary completed pairs. -/
def nativeCompletedVariationContract (g : SmoothRiemannianMetric I M)
    {G X : Type*} [MetricSpace X] (i : G → X) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  ∀ [IsFiniteMeasure μ], DenseRange i → ∀ q K : ℝ, 0 < q → 0 ≤ K →
    ∀ P : G → (M →ᵇ ℝ) →ₗ[ℝ] ℝ, (∀ x, nativeHeatFunctional μ K (P x)) →
      (∀ f, ∀ x y, |P x f - P y f| ≤ ‖f‖ / Real.sqrt (2 * q) * dist (i x) (i y) ∧
        |P x f - P y f| ≤ Real.sqrt K * ‖BoundedContinuousFunction.toLp 2 μ ℝ f‖ /
          Real.sqrt (2 * q) * dist (i x) (i y)) →
      ∃! k : X → Lp ℝ 2 μ,
        (∀ z, (∀ᵐ x ∂μ, 0 ≤ k z x ∧ k z x ≤ K) ∧
          (∫ x, k z x ∂μ) = 1 ∧ ‖k z‖ ^ 2 ≤ K) ∧
        (∀ f : M →ᵇ ℝ,
          let F := fun z => ∫ x, k z x * f x ∂μ
          Continuous F ∧ (∀ y, F (i y) = P y f) ∧
            ∀ c : ℝ, 0 ≤ c → (∀ x y, |P x f - P y f| ≤ c * dist (i x) (i y)) →
              ∀ x y, |F x - F y| ≤ c * dist x y) ∧
        ∀ y z, (∫ x, |k y x - k z x| ∂μ) ≤ dist y z / Real.sqrt (2 * q) ∧
          ‖k y - k z‖ ^ 2 ≤ K * dist y z ^ 2 / (2 * q)

omit [I.Boundaryless] in
/-- Both bounds refer to the very family representing all regular tests.
No choice of representatives at different poles needs to be coordinated. -/
theorem native_completed_variation (g : SmoothRiemannianMetric I M)
    {G X : Type*} [MetricSpace X] (i : G → X) : nativeCompletedVariationContract g i := by
  intro hμ hi q K hq hK P hP h
  let μ := riemannianVolumeMeasure I M g
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let z := Real.sqrt (2 * q)
  have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos two_pos hq)
  have hr := native_completed_row g i hμ hi K hK P hP (fun f =>
    ⟨‖f‖ / z, div_nonneg (norm_nonneg _) hz.le, fun x y => (h f x y).1⟩)
  obtain ⟨k, hk, htest⟩ := hr.exists
  refine ⟨k, ⟨hk, htest, ?_⟩, fun l hl => hr.unique ⟨hl.1, hl.2.1⟩ ⟨hk, htest⟩⟩
  intro a b
  have hp := div_nonneg (dist_nonneg (x := a) (y := b)) hz.le
  have hb := mul_nonneg (Real.sqrt_nonneg K) hp
  have hpair : (∫ x, |k a x - k b x| ∂μ) ≤ dist a b / z ∧
      ‖k a - k b‖ ≤ Real.sqrt K * (dist a b / z) := by
    refine native_row_difference μ (k a) (k b) _ _ hp hb ?_
    intro f
    have ht := (htest f).2.2
    constructor
    · refine (ht (‖f‖ / z) (by positivity) (fun x y => (h f x y).1) a b).trans ?_
      exact le_of_eq (by ring)
    refine (ht (Real.sqrt K * ‖BoundedContinuousFunction.toLp 2 μ ℝ f‖ / z)
      (by positivity) (fun x y => (h f x y).2) a b).trans ?_
    exact le_of_eq (by ring)
  refine ⟨hpair.1, (pow_le_pow_left₀ (norm_nonneg _) hpair.2 2).trans_eq ?_⟩
  unfold z
  rw [mul_pow, div_pow, Real.sq_sqrt hK, Real.sq_sqrt (mul_pos two_pos hq).le, mul_div_assoc]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_variation))

end DifferentialGeometry.PDE.RicciFlow
end
