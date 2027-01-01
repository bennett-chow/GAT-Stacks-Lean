/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SelectedResolution
import RicciFlow.Analysis.Elliptic.PotentialCover
import RicciFlow.Analysis.Elliptic.RegularMassExtension

/-! # The extension hypothesis from regular geometry and a local theorem

We construct the extension as the upper limit and check its admissibility.
We use the measure defined by extending the regular measure by zero.
The local extension principle and identifications on the regular part
are explicit hypotheses.
-/

open Filter Real Set
open scoped Topology ComplexOrder ContDiff

namespace MeasureTheory.RegularMassChart

variable {X Y J : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {d : ℕ} {C : RegularMassChart X Y d} {τ : Measure X} {m : (X → ℝ) → Measure X}
  {A : PotentialCover C.inclusion J}

/-- The compatibility needed for smooth strictly positive potentials
on the regular part. These tests say nothing about extensions across
the complement. -/
def HasRegularGeometry (C : RegularMassChart X Y d) (τ : Measure X)
    (m : (X → ℝ) → Measure X) (A : PotentialCover C.inclusion J) : Prop :=
  ∀ u : X → ℝ, (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) →
    (∀ x, (C.spatialMatrix u x).PosDef) →
    (∀ j, (fun z : C.inclusion ⁻¹' A.U j => u z + A.primitive j (C.inclusion z))
      ∈ A.regular j) ∧
    m u = τ.withDensity (fun x => ENNReal.ofReal (C.spatialMatrix u x).topCoefficient)

/-- The bounded extension and its two volume assertions are
consequences of the stated local principle, chart hypotheses
and regular geometry. -/
theorem ExtendsRegularMetrics.of_local
    (di : IsDenseInducing C.inclusion) (mi : Measurable C.inclusion)
    (mr : MeasurableSet (range C.inclusion)) (charts : ∀ x, map (C.chart x) (𝓝 0) = 𝓝 x)
    (reg : C.HasRegularGeometry τ m A) (localExt : A.ExtendsLocal) (a b : ℝ) :
    C.ExtendsRegularMetrics τ A.admissible (pushRegularMass C.inclusion m) a b := by
  intro u bound smooth pos
  have cu := continuous_of_centers charts smooth
  obtain ⟨tests, law⟩ := reg u smooth pos
  obtain ⟨adm, eq, bounds⟩ := localExt.extend di bound cu tests
  refine ⟨regularUpper C.inclusion u, adm, eq, regularUpper_measurable di bound,
    fun y => (bounds y).2, pushRegularMass_null mi mr m _, ?_⟩
  rw [pushRegularMass_restrict mi mr m eq, law]

end MeasureTheory.RegularMassChart
