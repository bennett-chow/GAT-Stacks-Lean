/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockInitial
import OriginalDiscClockReferenceSources

/-! # All positive clocks from the original bounded initial potential -/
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

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- The original L¹ trace supplies the early lower bound.
The velocity cap remains local to each proper positive slab. -/
def nativeDiscAffineInitialContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ [MeasurableSpace M] (μ : Measure M) [Measure.IsOpenPosMeasure μ]
    (u : M → ℝ) (K : ℝ), (∀ᵐ x ∂μ, -K ≤ u x) →
  ∀ (f : ℝ → C^∞⟮II, M; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II M)
    (R : M → ℝ) (A χ : Form E M 2) (T : ℝ), 0 < T →
    nativeDiscAffineClockPath h f g R A χ T →
    (∀ x, ∀ w : TangentSpace II x, let e := ![w, J x w]
      0 ≤ A x e + T * χ x e) →
    Tendsto (fun t => eLpNorm ((fun x => f t x) - u) 1 μ) (𝓝[>] 0) (𝓝 0) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo 0 T, ∀ x, |f t x| ≤ C) ∧
    ∀ s b : ℝ, 0 < s → s ≤ b → b < T →
      ∃ V : ℝ, 0 ≤ V ∧ ∀ t ∈ Icc s b, ∀ x,
        |2 * Real.log (riemannianVolumeDensity h (g t) x / R x)| ≤ V

/-- Use the physical speed on the given affine path and the L¹
trace in one fixed measure. No uniform limit at zero is required. -/
theorem native_disc_affine_initial (h : SmoothRiemannianMetric II M) :
    nativeDiscAffineInitialContract h := by
  intro _ μ _ u K hu f g R A χ T hT path hend hlim
  have hs : T / 3 ∈ Ioo 0 T := ⟨by positivity, by linarith⟩
  constructor
  · obtain ⟨C, _, hC, _⟩ := native_disc_affine_speed h f g R A χ T path hend _ hs
    exact native_disc_clock_initial μ (fun t x => f t x) u T (T / 3)
      (Module.finrank ℝ E) C K hs.1 (by linarith) (fun t _ => (f t).contMDiff.continuous)
      (fun x => (native_disc_affine_concavity h f g R A χ T path x).1)
      (fun t ht x => (hC t ht x).1) hu (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim)
  intro s b hs hsb hb
  obtain ⟨B, hB, _, hv⟩ := native_disc_affine_speed h f g R A χ T path hend s
    ⟨hs, hsb.trans_lt hb⟩
  exact ⟨B + B / (T - b), add_nonneg hB.le (div_nonneg hB.le (sub_nonneg.mpr hb.le)),
    hv b ⟨hsb, hb⟩⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_initial))

end DifferentialGeometry.PDE.RicciFlow
end
