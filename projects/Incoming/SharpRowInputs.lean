/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming heat formula.
-/
import CommonHeat

/-! # The incoming distance and one supremum over proper times and tests -/

noncomputable section
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology
namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V N : Type} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [ConnectedSpace V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, F)

/-- The dual heat distance at one proper clock in the actual metric completion. -/
def sliceGap (g : ℝ → SmoothRiemannianMetric II V)
    (ρ : ℝ → N → Measure V) (s : ℝ) (y z : N) : ℝ :=
  let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
  nativeDiscCompletedGap (ρ s y) (ρ s z)

/-- The one-sided limit of the dual heat gaps. -/
def deltaIn (T : ℝ) (g : ℝ → SmoothRiemannianMetric II V)
    (ρ : ℝ → N → Measure V) (y z : N) : ℝ :=
  limUnder (𝓝[<] T) (fun s => sliceGap g ρ s y z)

/-- The admissible tests vary with the proper clock. -/
def incomingValues (T : ℝ) (g : ℝ → SmoothRiemannianMetric II V)
    (ρ : ℝ → N → Measure V) (y z : N) : Set ℝ :=
  {r | ∃ s ∈ Ioo 0 T,
    let : LocallyCompactSpace V := Manifold.locallyCompact_of_finiteDimensional II
    let : PseudoMetricSpace V := (g s).toPseudoMetricSpace
    r ∈ completedTestValues (ρ s y) (ρ s z)}

/-- Equality, uniform convergence, and the exact least upper bound.
The limiting value is not required to be achieved at an interior time. -/
def SharpRows (T : ℝ) (g : ℝ → SmoothRiemannianMetric II V)
    (ρ : ℝ → N → Measure V) (D : N → N → ℝ) : Prop :=
  D = deltaIn T g ρ ∧
  TendstoUniformly (fun s (w : N × N) => sliceGap g ρ s w.1 w.2)
    (fun w => D w.1 w.2) (𝓝[<] T) ∧
  ∀ y z, IsLUB (incomingValues T g ρ y z) (D y z) ∧ D y z = sSup (incomingValues T g ρ y z)

end MMPCheck
end
