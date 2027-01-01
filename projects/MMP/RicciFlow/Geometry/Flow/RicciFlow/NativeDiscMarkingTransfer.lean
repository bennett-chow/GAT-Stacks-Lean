/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingAtlas

/-! # The fixed marking and transport of limiting distances -/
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

open scoped NNReal

/-- Fix the terminal marking before sampling and the sampling
homeomorphism before the choices of a distance family. -/
def nativeDiscMarkingTransferContract : Prop :=
  ∀ {Y W N : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
    [CompactSpace (UniformSpace.Completion W)] [MetricSpace N] [CompleteSpace N]
    (i : W → Y) (F : Y → N) (e : ℝ → W → W → ℝ≥0∞) (T L : ℝ),
    Dense (range i) → Continuous F → 0 < L →
    (∀ᶠ t in 𝓝[<] T, ∀ x y, edist (F (i x)) (F (i y)) ≤ ENNReal.ofReal L * e t x y) →
    (∀ x y, Tendsto (fun t => e t x y) (𝓝[<] T) (𝓝 (edist x y))) →
    let X := UniformSpace.Completion W
    ∃ H : X → N, LipschitzWith L.toNNReal H ∧ (∀ x : W, H x = F (i x)) ∧
      range H = range F ∧
      ∀ (μ : Measure W) [IsFiniteMeasure μ] (c : ℝ) (Q : ℕ),
        (∀ x : W, ∀ r : ℝ, 0 < r → r ≤ 1 → c * r ^ Q ≤ μ.real (Metric.ball x r)) →
        Metric.ScalarMarking.Sampling i F μ H L.toNNReal c Q →
        ∃ E : X ≃ₜ range F, (∀ x, (E x).val = H x) ∧
          ∀ δ : ℝ → X → X → ℝ,
            TendstoUniformly (fun s (z : X × X) => δ s z.1 z.2) (fun z => dist z.1 z.2)
              (𝓝[<] T) →
            let D := fun y z => dist (E.symm y) (E.symm z)
            let d := fun t y z => δ t (E.symm y) (E.symm z)
            TendstoUniformly (fun t (p : range F × range F) => d t p.1 p.2)
              (fun p => D p.1 p.2) (𝓝[<] T) ∧
            ∀ Δ : range F → range F → ℝ,
              (∀ y z, Tendsto (fun t => d t y z) (𝓝[<] T) (𝓝 (Δ y z))) → D = Δ

/-- Choose the extension using only distances before using mass
or sampling. All subsequent limits use that same extension. -/
theorem native_disc_marking_transfer : nativeDiscMarkingTransferContract := by
  intro Y W N _ _ _ _ _ _ _ _ _ _ i F e T L hd hF hL hl he X
  obtain ⟨H, ⟨hLip, htr, hr⟩, _⟩ := native_disc_marking_end i F e T L hd hF hL hl he
  refine ⟨H, hLip, htr, hr, ?_⟩
  intro μ _ c Q hb hs
  obtain ⟨E, hE, hlim⟩ :=
    native_disc_marking_iso i F μ H L.toNNReal c Q hLip htr hr hb hs
  exact ⟨E, hE, fun δ => hlim δ T⟩

end DifferentialGeometry.PDE.RicciFlow
end
