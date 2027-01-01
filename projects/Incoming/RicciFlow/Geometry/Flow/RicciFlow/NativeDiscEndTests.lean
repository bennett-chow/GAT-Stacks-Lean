/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndLocus

/-! # The literal dual supremum on a proper completion -/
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

open scoped BoundedContinuousFunction

/-- Pull the full dual supremum back along the completion isometry.
Use the Borel pushforward of each individual measure. -/
def nativeDiscEndTestsContract : Prop :=
  ∀ {U X : Type*} [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [CompactSpace (UniformSpace.Completion U)] (ν : X → Measure U),
    let C := UniformSpace.Completion U
    letI : MeasurableSpace C := borel C
    let i : U → C := fun x => x
    let μ := fun z => (ν z).map i
    let Z := {u : X → ℝ | ∃ f : U →ᵇ ℝ,
      (∀ x y, edist (f x) (f y) ≤ edist x y) ∧ (fun z => ∫ x, f x ∂ν z) = u}
    ∀ z w : X, nativeHeatGap Z z w =
      sSup {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
        |(∫ x, f x ∂μ z) - ∫ x, f x ∂μ w| = r}

open UniformSpace

/-- Extension preserves the exact test constant. The extra zero in the
physical gap is itself realized by the zero function. -/
theorem native_disc_end_tests : nativeDiscEndTestsContract := by
  intro U X _ _ _ _ ν C i μ Z z w
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  have hi : Isometry i := Completion.coe_isometry
  have he (f : C → ℝ) (hf : LipschitzWith 1 f) (y : X) :
      (∫ x, f x ∂μ y) = ∫ x, f (i x) ∂ν y :=
    integral_map hi.continuous.measurable.aemeasurable hf.continuous.aestronglyMeasurable
  unfold nativeHeatGap
  apply congrArg sSup
  ext r
  constructor
  · rintro (h | ⟨u, ⟨f, hf, rfl⟩, rfl⟩)
    · refine ⟨fun _ => 0, fun x y => ?_, ?_⟩
      · simp
      · simp [h]
    · have hl : LipschitzWith 1 f := fun x y => by simpa using hf x y
      refine ⟨Completion.extension f, hl.completion_extension, ?_⟩
      rw [he _ hl.completion_extension, he _ hl.completion_extension, Real.dist_eq]
      simp only [i, Completion.extension_coe hl.uniformContinuous]
  rintro ⟨f, hf, rfl⟩
  let g : U →ᵇ ℝ := (BoundedContinuousFunction.mkOfCompact
    (⟨f, hf.continuous⟩ : C(C, ℝ))).compContinuous ⟨i, hi.continuous⟩
  refine Or.inr ⟨_, ⟨g, ?_, rfl⟩, ?_⟩
  · intro x y
    change edist (f (i x)) (f (i y)) ≤ edist x y
    simpa [hi.edist_eq] using hf (i x) (i y)
  · rw [he _ hf, he _ hf, Real.dist_eq]
    rfl

end DifferentialGeometry.PDE.RicciFlow
end
