/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatUntil
import OriginalHeatIntrinsicGluingSources

/-! # Full forward heat and smoothing from geometry -/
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
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- Existence and uniqueness before T, then simultaneous smoothing over all clocks. -/
def nativeHeatFromGeometryContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ α s T : ℝ, α < s → s < T → nativeVarianceGeometry S α T →
    (∀ (B : ℝ) (f : M → ℝ), Continuous f → 0 ≤ B → (∀ x, |f x| ≤ B) →
      ∃ U, nativeContinuousHeat S s T U ∧ U s = f ∧
        (∀ t ∈ Ico s T, ∀ x, |U t x| ≤ B) ∧
        ∀ V, nativeContinuousHeat S s T V → V s = f → EqOn U V (Ico s T)) ∧
    (PreconnectedSpace M → ∀ q C B : ℝ, 1 < q → 0 < C → 0 ≤ B →
      (∀ t ∈ Ioo s T, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x) →
      (∀ t ∈ Ioo s T, nativeSupportAll (S.family.metric t) (1 - 1 / q) C) →
      ∃ K : ℝ, 0 < K ∧ nativeScalarSmoothing S s T
        (fun r t => K / (t - r) ^ (q / (q - 1))) (fun r => K / (T - r) ^ (q / (q - 1))))

open private proper_clock from OriginalScalarPathsSources

private lemma original_heat {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) {α s T : ℝ} (ha : α < s) (ht : s < T)
    (hg : nativeVarianceGeometry S α T) (B : ℝ) (f : M → ℝ) (hf : Continuous f)
    (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) :
    ∃ U, nativeContinuousHeat S s T U ∧ U s = f ∧
      (∀ t ∈ Ico s T, ∀ x, |U t x| ≤ B) ∧
      ∀ V, nativeContinuousHeat S s T V → V s = f → EqOn U V (Ico s T) :=
  native_heat_until S hS s T ht (proper_clock S hg ha ht).2.2.2.2 f B
    (fun c hc => native_proper_heat_existence S hS α s c T B f ha hc.1 hc.2 hg hf hB hb)

/-- Uniform smoothing without a supplied heat solver, row, or kernel bound. -/
theorem native_heat_from_geometry {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeHeatFromGeometryContract S := by
  intro hS α s T ha ht hg
  refine ⟨original_heat S hS ha ht hg, ?_⟩
  intro hp q C B hq hc hB hb hsupp
  refine native_forward_smoothing S hS α s T q C B ha ht hq hc hB hg hb hsupp ?_
  intro r hr f
  obtain ⟨U, hU, hf, _⟩ :=
    original_heat S hS (ha.trans_le hr.1) hr.2 hg ‖f‖ f f.continuous (norm_nonneg _)
      (fun x => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
  exact ⟨U, hU, hf⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_heat_from_geometry))

end DifferentialGeometry.PDE.RicciFlow
end
