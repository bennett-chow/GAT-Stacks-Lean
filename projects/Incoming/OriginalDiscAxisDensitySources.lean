/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAxisDensity
import OriginalDiscHeatFamilySources

/-! # One discrepancy exponent before the resolution chart cover -/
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

open FCapacityDistinctPrimeDensity (admissibleExponent exceptional closedPolydisc localNorms)
open FCapacityDistinctPrimeDensity.Proof
local notation "sncWeight" => FCapacityDistinctPrimeDensity.density

/-- Choose the exponent using the original finite discrepancies
before choosing a center or a radius. -/
def nativeDiscChartDensityContract : Prop :=
  ∀ {ι : Type*} [Fintype ι] (α : ι → ℝ), (∀ i, -1 < α i) →
    ∃ q : ℝ, admissibleExponent α q ∧
    ∀ {Y : Type*} [TopologicalSpace Y] (r : Y → ι → ℝ) (b : Y → ℝ),
    (∀ i, Continuous fun y => r y i) → Continuous b → (∀ y, 0 < b y) →
    ∀ (n : ℕ) (p : Y) (χ : OpenPartialHomeomorph Y (Model (n + 2))),
    p ∈ χ.source → χ p = 0 → (∃ (I : Finset ι) (j : ι → Fin (n + 2)),
      Set.InjOn j (I : Set ι) ∧ nativeDiscAxisGerms r p χ I j) →
    let F := sncWeight (fun i y => r y i) α b
    let D := exceptional (fun i y => r y i)
    let ψ := fun z : Fin (n + 2) → ℂ => χ.symm (WithLp.toLp 2 z)
    ∃ R : ℝ, 0 < R ∧
      let K := closedPolydisc (n + 2) R
      K ⊆ WithLp.toLp 2 ⁻¹' χ.target ∧
      volume.restrict K (ψ ⁻¹' D) = 0 ∧ MemLp (F ∘ ψ) (ENNReal.ofReal q) (volume.restrict K)

/-- The exponent depends only on the finite discrepancies.
In particular it is independent of the radius used at a given center. -/
theorem native_disc_chart_density : nativeDiscChartDensityContract := by
  intro ι _ α hα
  obtain ⟨q, hq⟩ := exists_admissibleExponent α hα
  refine ⟨q, hq, ?_⟩
  intro Y _ r b hr hb hbp n p χ hp h0 h
  obtain ⟨I, j, hj, hg⟩ := h
  exact native_disc_axis_density r α b hr hb hbp q hq n p χ hp h0 I j hj hg

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_chart_density))

end DifferentialGeometry.PDE.RicciFlow
end
