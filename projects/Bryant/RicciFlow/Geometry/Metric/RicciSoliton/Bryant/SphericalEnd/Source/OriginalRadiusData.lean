/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalLimitSupport
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OriginalSourceIntervals
import RicciFlow.Bamler.MetricFlow.OriginalSourceReindex
import RicciFlow.Bamler.MetricFlow.SmoothConvergence
import RicciFlow.Bamler.Regularity.CurvatureRadius

/-! # A continuous curvature radius along the actual closed source sequence

The original-data curvature-radius theorem is applied to the compact Ricci
flow metrics, their physical heat kernels, the actual second poles and the
same measured correspondence. Positivity detects smooth convergence. No
density or relative compactness of that smooth locus is assumed here.
-/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Manifold Topology ENNReal NNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)

/-- Pairs indexed with the precise support convention of the native original-source theorem. -/
abbrev originalPairs (o : Option ℕ) : MetricFlowPair.{u} (o.elim (Iic (0 : ℝ)) physicalWindow) :=
  match o with
  | none => ofConjugateHeatFlowSupport μ
  | some k => ofConjugateHeatFlowSupport (B.measures k)

/-- The full metric flows used for original source point convergence. -/
abbrev originalFullFlows (o : Option ℕ) : MetricFlow.{u} (B.originalPairs o).times :=
  match o with
  | none => (ofConjugateHeatFlowSupport μ).flow
  | some k => B.flow k

/-- Re-express the canonical correspondence with the support-indexed domain family.
Each embedding, metric, and admitted time is inherited from the physical sequence. -/
def originalCorrespondenceOnSupports : Correspondence.{u, u} B.originalFullFlows (Iic (0 : ℝ)) where
  Space := B.canonicalCorrespondence.Space
  metric := B.canonicalCorrespondence.metric
  times := B.canonicalCorrespondence.times
  subset_ambient := B.canonicalCorrespondence.subset_ambient
  subset_domain := by intro o; cases o <;> exact B.canonicalCorrespondence.subset_domain _
  embedding := fun o => match o with
    | none => B.canonicalCorrespondence.embedding none
    | some k => B.canonicalCorrespondence.embedding (some k)
  isometry_embedding := by intro o; cases o <;> exact B.canonicalCorrespondence.isometry_embedding _

/-- The same physical measured convergence holds in this original-source convention. -/
theorem originalCorrespondenceOnSupports_tendsto (a b : ℝ) (hab : Icc a b ⊆ Iic (0 : ℝ)) :
    Tendsto (fun k => (B.originalCorrespondenceOnSupports.restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc a b ⊆ Iic (0 : ℝ))).fDistanceWithin
      (some k) none (B.measures k) (ofConjugateHeatFlowSupport μ).conjugate ∅) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (B.canonicalCorrespondence_tendsto a b hab) (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro k
  apply le_fDistanceWithin
  intro r D
  exact fDistanceWithin_le_of_comparison
    ⟨D.positive, D.exceptional, D.measurable_exceptional, D.exceptional_subset,
      D.retained, D.defined, D.coupling, D.isCoupling, D.volume_le, D.kernel_cost_le⟩

/-- An actual curvature-radius selection for the physical sequence. At each
strict-past point the radius detects membership in the native smooth set and
is the limit along every convergent choice of points in the same subsequence. -/
def HasOriginalRadiusSelection : Prop :=
  ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
    let Pinf := ofConjugateHeatFlowSupport μ
    let Cρ := reindexOriginalSources Pinf B.flow B.measures ρ B.originalCorrespondenceOnSupports
    let domainsρ : Option ℕ → Set ℝ := fun o => o.elim (Iic (0 : ℝ)) (fun k => physicalWindow (ρ k))
    let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
      | none => Pinf | some k => ofConjugateHeatFlowSupport (B.measures (ρ k))
    ∃ C1 : Correspondence.{u, u} (fun o => (Pρ o).flow) (Iic 0),
      HEq C1 (Cρ.restrictSourceSupport (fun k => B.measures (ρ k))) ∧ C1.times = Cρ.times ∧
      ConvergesWithinOnCompacts Pρ C1 ∅ ∧
      ∃ (hI : ∀ o, (Pρ o).times.OrdConnected) (hIn : ∀ o, (Pρ o).times.Nontrivial)
        (hcompat : RegularPartsCompatible Pρ) (r : Pinf.flow.SpaceTime → ℝ≥0∞),
        ContinuousOn r {z | (z.time : ℝ) < 0} ∧
        (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < 0 →
          (r z = 0 ↔ z ∉ smoothSet C1 ∅ hI hIn hcompat)) ∧
        (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < 0 →
          (0 < r z ↔ z ∈ smoothSet C1 ∅ hI hIn hcompat)) ∧
        ∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < 0 →
          ∀ (t : ∀ k, physicalWindow (ρ k)) (x : ℕ → S.Space),
            Cρ.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ →
            Tendsto (fun k => curvatureRadius (B.originalSolution (ρ k)) (x k) (t k))
              atTop (𝓝 (r z))

end BryantBlueprint.PhysicalSourceSlabs
