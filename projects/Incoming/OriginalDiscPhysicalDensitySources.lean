/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPhysicalDensity
import OriginalDiscAxisDensitySources

/-! # Global integrability on the original compact resolution -/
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

/-- The same exponent controls the zero extension for physical
volume on the compact resolution, including its exceptional locus. -/
def nativeDiscAdaptedLpContract (g : SmoothRiemannianMetric II M) : Prop :=
  let μ := riemannianVolumeMeasure II M g
  IsCompact (univ : Set M) → ∀ {ι : Type*} [Fintype ι] (α : ι → ℝ), (∀ i, -1 < α i) →
    ∃ q : ℝ, admissibleExponent α q ∧
    ∀ (r : M → ι → ℝ) (b : M → ℝ), (∀ i, Continuous fun y => r y i) →
    Continuous b → (∀ y, 0 < b y) → ∀ n : ℕ, Module.finrank ℂ E = n + 2 →
    (∀ p, ∃ χ : OpenPartialHomeomorph M (Model (n + 2)),
      p ∈ χ.source ∧ χ p = 0 ∧
      ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, E) ∞ χ.symm χ.target ∧
      ∃ (I : Finset ι) (j : ι → Fin (n + 2)),
        Set.InjOn j (I : Set ι) ∧ nativeDiscAxisGerms r p χ I j) →
    μ (exceptional (fun i y => r y i)) = 0 ∧
      MemLp (sncWeight (fun i y => r y i) α b) (ENNReal.ofReal q) μ

/-- Apply compact localization for both conclusions using the same
physical chart neighborhoods and the same exponent at all centers. -/
theorem native_disc_adapted_lp (g : SmoothRiemannianMetric II M) :
    nativeDiscAdaptedLpContract g := by
  unfold nativeDiscAdaptedLpContract
  intro μ hcompact ι _ α hα
  let : CompactSpace M := ⟨hcompact⟩
  obtain ⟨q, hq, hchart⟩ := native_disc_chart_density α hα
  refine ⟨q, hq, ?_⟩
  intro r b hr hb hbp n hn hc
  let r' := fun i y => r y i
  let F := sncWeight r' α b
  let D := exceptional r'
  have hF : Measurable F := measurable_density r' α b hr hb
  have hD : MeasurableSet D := (isClosed_exceptional r' hr).measurableSet
  have hh (p : M) : ∃ S ∈ 𝓝 p, μ.restrict S D = 0 ∧ MemLp F (ENNReal.ofReal q) (μ.restrict S) := by
    obtain ⟨χ, hp, h0, hd, he, hg⟩ := hc p
    obtain ⟨R, hR, hK, hz, hl⟩ := hchart r b hr hb hbp n p χ hp h0 hg
    exact ⟨_, native_disc_physical_density g F D hF hD _ _ hn p χ hp h0 hd he _
      (isCompact_closedPolydisc _ R) (closedPolydisc_mem_nhds _ hR) hK hz hl⟩
  choose S hS hs using hh
  refine ⟨measure_zero_of_compact_local μ D hD (fun p => ⟨_, hS p, (hs p).1⟩), ?_⟩
  have hpos : 0 < q := zero_lt_one.trans hq.1
  exact memLp_of_compact_local μ F _ hF.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
    (fun p => ⟨_, hS p, (hs p).2⟩)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_adapted_lp))

end DifferentialGeometry.PDE.RicciFlow
end
