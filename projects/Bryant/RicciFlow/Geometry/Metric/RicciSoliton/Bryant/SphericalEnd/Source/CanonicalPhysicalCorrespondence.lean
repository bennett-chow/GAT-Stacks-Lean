/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalPhysicalFlows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCorrespondence

/-! # One correspondence for the genuine canonical smooth source flows

Bamler III's original-data formulation compares terminal-pole conjugate
flows of the full smooth metrics with the distinguished flow on the limit.
The single correspondence below is built from the closed-source nested
tangent and retains its actual limit. Every finite closed past window
eventually lies in the open-left normalized physical source intervals.
-/

noncomputable section
open Set Filter MeasureTheory Bamler Function TopologicalSpace
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.PhysicalSourceSlabs
universe u
variable {S : ClosedFlowSource.{u}} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {R : PhysicalTangentSequence S Q} (B : PhysicalSourceSlabs R)
attribute [local instance] PhysicalTangentSequence.scale_ne PhysicalTangentSequence.secondScale_ne
open MetricFlow MetricFlowPair

/-- Actual time domains of the canonical full flows, including the terminal
source slices that the approximating past pairs omitted. -/
abbrev domains : Option ℕ → Set ℝ := fun o => o.elim Q.times physicalWindow

/-- The full original smooth flows at the finite indices, with the given
measured tangent at the limit index. -/
def fullFlows : ∀ o, MetricFlow.{u} (domains (Q := Q) o)
  | none => Q.flow
  | some j => B.flow j

/-- Second-pole heat kernels and the original distinguished flow on the limit. -/
def designated : ∀ o, (B.fullFlows o).ConjugateHeatFlow
  | none => Q.conjugate
  | some j => B.measures j

private abbrev comparisonPairs (o : Option ℕ) :=
  rescaledPairFamily (fun n =>
    (S.flow.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)).pointedPast
      ⟨R.secondTime, R.actual n⟩ (R.secondPole n)) R.secondTime Q R.secondScale (o.map B.index)

private abbrev originalCorrespondence : Correspondence.{u, u} (fun o => (B.comparisonPairs o).flow)
    (Iic (0 : ℝ)) :=
  R.correspondence.reindex (Option.map B.index)

private def transport : B.originalCorrespondence.SliceTransport B.fullFlows where
  e i t := by
    cases i with
    | none => exact IsometryEquiv.refl _
    | some j =>
      exact B.sliceIsometry j ⟨t, B.originalCorrespondence.subset_domain _ t.2.1⟩ t.2.2
  kernel i s t h x := by
    cases i with
    | none => exact Measure.map_id
    | some j =>
      exact B.map_sliceIsometry_kernel j
        (v := ⟨s,B.originalCorrespondence.subset_domain _ s.2.1⟩)
        (w := ⟨t,B.originalCorrespondence.subset_domain _ t.2.1⟩) s.2.2 t.2.2 h x

/-- The canonical common correspondence of the original-data regularity
theorems: its finite indices use full Ricci-flow slices and kernels. -/
def canonicalCorrespondence : Correspondence.{u, u} B.fullFlows (Iic (0 : ℝ)) :=
  B.transport.correspondence

/-- The zero-avoidance of the measured nested approximants costs no time:
the inherited ambient remains complete and separable all the way to time zero. -/
theorem canonicalCorrespondence_complete (t : Iic (0 : ℝ)) :
    CompleteSpace (B.canonicalCorrespondence.Space t) := R.complete t

theorem canonicalCorrespondence_separable (t : Iic (0 : ℝ)) :
    SeparableSpace (B.canonicalCorrespondence.Space t) := R.separable t

theorem canonicalCorrespondence_limit_times :
    B.canonicalCorrespondence.times none = Q.times := by
  change B.originalCorrespondence.times none ∩ Q.times = Q.times
  rw [show B.originalCorrespondence.times none = Q.times from R.times_eq, inter_self]

/-- Fixed finite windows eventually survive the left truncation. -/
theorem eventually_subset_physicalWindow (a b : ℝ) (h : Icc a b ⊆ Iic (0 : ℝ)) :
    ∀ᶠ j in atTop, Icc a b ⊆ physicalWindow j := by
  obtain ⟨N,hN⟩ := exists_nat_gt (-a)
  filter_upwards [eventually_ge_atTop N] with j hj t ht
  have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
  exact ⟨by linarith [ht.1],h ht⟩

/-- Actual convergence in the full-source correspondence on every finite
closed time window. This is the distance hypothesis in Bamler III's
original-data formulations, with the correct greatest-time kernels. -/
theorem canonicalCorrespondence_tendsto (a b : ℝ) (h : Icc a b ⊆ Iic (0 : ℝ)) :
    Tendsto (fun j => (B.canonicalCorrespondence.restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc a b ⊆ Iic (0 : ℝ))).fDistanceWithin
        (some j) none (B.measures j) Q.conjugate ∅) atTop (𝓝 0) := by
  apply B.transport.tendsto_fDistanceWithin_on_compacts B.designated _ _
    (fun t ht => B.originalCorrespondence.subset_domain _ ht)
    (fun a b => eventually_subset_physicalWindow a b) a b h
  · intro i t
    cases i with
    | none => exact Measure.map_id
    | some j =>
      exact B.map_sliceIsometry_probability j ⟨t, B.originalCorrespondence.subset_domain _ t.2.1⟩
        t.2.2
  · exact R.converges.comp_strictMono B.strictMono

end BryantBlueprint.PhysicalSourceSlabs
