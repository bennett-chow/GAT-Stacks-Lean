/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockConcavity
import OriginalDiscClockLimitSources

/-! # Clock concavity and the corrected frozen potential -/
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

/-- Concavity, speed order and the exact corrected frozen
inequality at every original spatial point. -/
def nativeDiscAffineConcavityContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ (f : ℝ → C^∞⟮II, M; ℝ⟯) (g : ℝ → SmoothRiemannianMetric II M)
    (R : M → ℝ) (A χ : DifferentialForm II M 2) (T : ℝ),
    nativeDiscAffineClockPath h f g R A χ T →
    let d : ℝ := Module.finrank ℝ E
    ∀ x, let v := fun t => 2 * Real.log (riemannianVolumeDensity h (g t) x / R x)
    ConcaveOn ℝ (Ioo 0 T) (fun t => f t x - d * t * Real.log t) ∧
    AntitoneOn (fun t => v t - d * Real.log t) (Ioo 0 T) ∧
    ∀ t ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T,
      0 ≤ (b - t) * v t + f t x - f b x + d * (b * Real.log (b / t) - (b - t))

/-- Common positive start for both clocks. Their form
comparison is equality, regardless of the affine drift. -/
theorem native_disc_affine_concavity (h : SmoothRiemannianMetric II M) :
    nativeDiscAffineConcavityContract h := by
  intro f g R A χ T hp d x
  refine native_disc_clock_concavity T d (fun t => f t x) _
    (fun t ht => hp.2.2.1 t ht x) ?_
  intro r b p q u w hr hb hp' hq hsum hu hw hweight ht ht₁ ht₂
  have hid (c : ℝ) : p * c + q * c = c := by rw [← add_mul, hsum, one_mul]
  have hc := native_disc_affine_comparison h f g R A χ T hp
    (fun _ : Fin 2 => r) ![p, q] ![u, w] r b 0 hb.le hr ht
    (by intro i; fin_cases i <;> first | exact hp' | exact hq)
    (by intro i; fin_cases i <;> first | exact hu | exact hw)
    (by simpa [Fin.sum_univ_two] using hweight)
    (fun _ => hr) (by intro i; fin_cases i <;> first | exact ht₁ | exact ht₂)
    (by intro y; simp [Fin.sum_univ_two, hid])
    (by intro y z; simp [Fin.sum_univ_two, hid]) x
  simpa [Fin.sum_univ_two, d] using hc

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_affine_concavity))

end DifferentialGeometry.PDE.RicciFlow
end
