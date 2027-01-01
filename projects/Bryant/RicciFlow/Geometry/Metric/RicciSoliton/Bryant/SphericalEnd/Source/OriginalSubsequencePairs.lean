/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalRadiusData
import RicciFlow.Bamler.MetricFlow.SourceSupportPairConvergence

/-! # Measured convergence of every original source subsequence on its heat supports -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.MetricFlow.Correspondence
open scoped ENNReal Topology
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- Supported physical pairs along a specified sequence of normalized closed flows. -/
abbrev subsequencePairs (ρ : ℕ → ℕ) (o : Option ℕ) :
    MetricFlowPair.{u} (o.elim (Iic (0 : ℝ)) (fun k => physicalWindow (ρ k))) :=
  match o with
  | none => ofConjugateHeatFlowSupport μ
  | some k => ofConjugateHeatFlowSupport (B.measures (ρ k))

/-- The subsequence may be chosen in advance, for example to put a whole past
band inside every smooth flow's domain. Its measured limit remains fixed. -/
theorem exists_convergent_subsequence_supports {ρ : ℕ → ℕ} (hρ : StrictMono ρ) :
    ∃ C : Correspondence.{u, u} (fun o => (B.subsequencePairs ρ o).flow) (Iic 0),
      ConvergesWithinOnCompacts (B.subsequencePairs ρ) C ∅ := by
  let Pinf := ofConjugateHeatFlowSupport μ
  let Cρ := reindexOriginalSources Pinf B.flow B.measures ρ B.originalCorrespondenceOnSupports
  obtain ⟨C, _, _, hpair, _⟩ := exists_restrictSourceSupport_pairConvergence Pinf
    (fun j => B.flow (ρ j)) (fun j => B.measures (ρ j)) Cρ
  refine ⟨C, hpair ∅ ?_⟩
  intro a b hab
  refine ⟨?_, hρ.tendsto_atTop.eventually (eventually_subset_physicalWindow a b hab), ?_⟩
  · rw [sdiff_eq_empty.mpr hab, measure_empty]
  · have hh := ((B.originalCorrespondenceOnSupports_tendsto a b hab).comp hρ.tendsto_atTop).congr'
      (Eventually.of_forall fun k => (fDistanceWithin_reindexOriginalSources_restrictTime
        Pinf B.flow B.measures B.originalCorrespondenceOnSupports ρ k (B.measures (ρ k))
          Pinf.conjugate ∅ (Icc a b)).symm)
    simpa only [empty_inter] using hh

end BryantBlueprint.PhysicalSourceSlabs
