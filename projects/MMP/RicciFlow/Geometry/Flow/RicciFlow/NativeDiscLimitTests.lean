/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLimitForm

/-! # Full terminal limits for integrable tests -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- Terminal L¹ and fixed integrable tests for the extension
by zero along an embedding of full measure. -/
def nativeDiscLimitTestsContract : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (j : X → Y) (f : ℝ → X → ℝ)
    (φ : X → ℝ) (T B : ℝ), MeasurableEmbedding j → (∀ᵐ y ∂μ, y ∈ range j) →
    0 < T → 0 ≤ B → (∀ t, Measurable (f t)) →
    (∀ t ∈ Ioo 0 T, ∀ x, |f t x| ≤ B) →
    (∀ x, Tendsto (fun t => f t x) (𝓝[<] T) (𝓝 (φ x))) →
    let F := fun t => Function.extend j (f t) (0 : Y → ℝ)
    let P := Function.extend j φ (0 : Y → ℝ)
    Measurable P ∧ (∀ y, |P y| ≤ B) ∧ Integrable P μ ∧
    (∀ ψ : Y → ℝ, (∀ x, ψ (j x) = φ x) → ψ =ᵐ[μ] P) ∧
    Tendsto (fun t => ∫ y, |F t y - P y| ∂μ) (𝓝[<] T) (𝓝 0) ∧
    ∀ q : Y → ℝ, Integrable q μ →
      Tendsto (fun t => ∫ y, F t y * q y ∂μ) (𝓝[<] T) (𝓝 (∫ y, P y * q y ∂μ))

/-- The bound passes through the full terminal filter. Values off
the embedded locus affect neither the L¹ limit nor the tests. -/
theorem native_disc_limit_tests : nativeDiscLimitTestsContract := by
  intro X Y _ _ μ _ j f φ T B hj ha ht hb hf hB hlim F P
  have hF (t) : Measurable (F t) := hj.measurable_extend (hf t) measurable_const
  have hl (y) : Tendsto (fun t => F t y) (𝓝[<] T) (𝓝 (P y)) := by
    by_cases hy : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hy
      simpa only [F, P, hj.injective.extend_apply] using hlim x
    simp only [F, P, Function.extend_apply' _ _ _ hy]
    exact tendsto_const_nhds
  have hm : Measurable P :=
    measurable_of_tendsto_metrizable' (𝓝[<] T) hF (tendsto_pi_nhds.mpr hl)
  have hu (t) (ht' : t ∈ Ioo 0 T) (y : Y) : |F t y| ≤ B := by
    by_cases hy : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hy
      simpa only [F, hj.injective.extend_apply] using hB t ht' x
    simpa only [F, Function.extend_apply' _ _ _ hy, Pi.zero_apply, abs_zero] using hb
  have hp (y) : |P y| ≤ B :=
    le_of_tendsto (hl y).abs (eventually_of_mem (Ioo_mem_nhdsLT ht) fun t h => hu t h y)
  have hi : Integrable P μ := (integrable_const B).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hp y)
  refine ⟨hm, hp, hi, ?_, ?_, ?_⟩
  · intro ψ hψ
    filter_upwards [ha] with y hy
    obtain ⟨x, rfl⟩ := hy
    exact (hψ x).trans (hj.injective.extend_apply φ 0 x).symm
  · rw [← integral_zero Y ℝ (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B + B)
      (Eventually.of_forall fun t => ((hF t).sub hm).abs.aestronglyMeasurable)
      ?_ (integrable_const _) (ae_of_all _ fun y => ?_)
    · filter_upwards [Ioo_mem_nhdsLT ht] with t ht'
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hu t ht' y) (hp y))
    simpa only [sub_self, abs_zero] using ((hl y).sub_const (P y)).abs
  intro q hq
  refine tendsto_integral_filter_of_dominated_convergence (fun y => B * ‖q y‖)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable.mul hq.aestronglyMeasurable)
    ?_ (hq.norm.const_mul B) (ae_of_all _ fun y => (hl y).mul_const (q y))
  filter_upwards [Ioo_mem_nhdsLT ht] with t ht'
  refine ae_of_all _ fun y => ?_
  rw [norm_mul, Real.norm_eq_abs (F t y)]
  exact mul_le_mul_of_nonneg_right (hu t ht' y) (norm_nonneg _)

end DifferentialGeometry.PDE.RicciFlow
end
