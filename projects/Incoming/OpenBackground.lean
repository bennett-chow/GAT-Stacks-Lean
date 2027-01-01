/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of the geometric forms and the volume.
-/
import PositiveConcavity
import RegularMeans
import OpenVolumeTrace
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints
import RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype


noncomputable section
open Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)
open private open_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenEndpoints
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass

omit [T2Space M] [FiniteDimensional ℂ E] in
/-- Restrict a semipositive form with the actual complex structure. -/
theorem open_semipos (Ω : TopologicalSpace.Opens M) {A : Form E M 2}
    (ha : ∀ y, SemiposAt A y) :
    ∀ x, SemiposAt (pullback (Subtype.val : Ω → M) contMDiff_subtype_val A) x := by
  intro x v
  rw [open_pair, HolomorphicPullbackHarmonic.canonicalJ_restrictOpen Ω x v]
  exact ha x v

/-- The scalar solution supplies the sign of the full form, including
its time-dependent potential. -/
theorem positive_form (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω]
    {T : ℝ} {A χ : Form E Ω 2} {μ : Measure Ω}
    {φ : ℝ → C^∞⟮II, Ω; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II Ω}
    (sol : PositiveSolution T A χ μ φ g) :
    ∀ t ∈ Ioo 0 T, ∀ x, SemiposAt (A + t • χ + manifoldDdc J (φ t) (φ t).contMDiff) x := by
  intro t ht
  rw [← (sol.2.2.1 t ht).2]
  exact (hermitian_reference (g t) (sol.2.2.1 t ht).1).2

end MMPCheck
end
