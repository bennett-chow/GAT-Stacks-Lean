/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomSlabs

/-! # Convergence of the original rescaled closed flows in a physical correspondence -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)

theorem slab_kernelMeasure (i : ℕ) {v w : E.window i} (h : v ≤ w) (x : S.Space) :
    (E.slabFlow i).kernel v w h x =
      conjugateKernelMeasure (E.slabSolution i).base.metric (E.zoomKernel i) w x v := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  exact metricFlowOfRicciFlowOn_kernel ordConnected_Ioc (E.slab_ricci i) (E.slab_kernel i) h x

/-- At every shared time, the physical slice identification is onto the whole closed manifold. -/
def slabSliceIsometry (i : ℕ) (v : (E.stage i).times) (hv : (v : ℝ) ∈ E.window i) :
    (E.stage i).flow.Slice v ≃ᵢ (E.slabFlow i).Slice ⟨v,hv⟩ := by
  let f : (E.stage i).flow.Slice v → (E.slabFlow i).Slice ⟨v,hv⟩ := E.coordinate i v
  have hf : Isometry f := fun x y => (E.coordinate_edist i v x y).symm
  exact ⟨Equiv.ofBijective f ⟨hf.injective,E.surjective_coordinate i v⟩,hf⟩

abbrev domains (o : Option ℕ) := o.elim Q.times E.window

def fullFlows : ∀ o : Option ℕ, MetricFlow.{u} (E.domains o)
  | none => Q.flow
  | some i => E.slabFlow i

def designated : ∀ o, (E.fullFlows o).ConjugateHeatFlow
  | none => Q.conjugate
  | some i => E.slabMeasure i

private def transport : E.correspondence.SliceTransport E.fullFlows where
  e i s := by
    cases i with
    | none => exact IsometryEquiv.refl _
    | some i => exact E.slabSliceIsometry i ⟨s,E.correspondence.subset_domain _ s.2.1⟩ s.2.2
  kernel i s v h x := by
    cases i with
    | none => exact Measure.map_id
    | some i =>
      exact (E.map_coordinate_kernel i (v := ⟨s,E.correspondence.subset_domain _ s.2.1⟩)
        (w := ⟨v,E.correspondence.subset_domain _ v.2.1⟩) h x).trans
        (E.slab_kernelMeasure i (v := ⟨s,s.2.2⟩) (w := ⟨v,v.2.2⟩) h _).symm

/-- A full-source correspondence for the compact normalized Ricci flows. -/
def physicalCorrespondence : Correspondence.{u,u} E.fullFlows (Iic (0 : ℝ)) :=
  E.transport.correspondence

theorem physicalCorrespondence_tendsto (a b : ℝ) (h : Icc a b ⊆ Iic (0 : ℝ)) :
    Tendsto (fun i => (E.physicalCorrespondence.restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc a b ⊆ Iic (0 : ℝ))).fDistanceWithin
        (some i) none (E.slabMeasure i) Q.conjugate ∅) atTop (𝓝 0) := by
  apply E.transport.tendsto_fDistanceWithin_on_compacts E.designated _ E.converges
    (fun s hs => E.correspondence.subset_domain _ hs) E.eventually_subset_window a b h
  intro o s
  cases o with
  | none => exact Measure.map_id
  | some i =>
    let v : E.window i := ⟨s,s.2.2⟩
    have ht := (E.slabFlow i).conjugateHeatKernelOfGreatest_probability
      (E.greatest i) (E.point i).val v
    exact (E.map_coordinate_probability i ⟨s,E.correspondence.subset_domain _ s.2.1⟩).trans
      ((E.slab_kernelMeasure i (v := v) (w := ⟨0,(E.greatest i).1⟩) v.2.2
        (E.point i).val).symm.trans ht.symm)

/-- Supported source pairs in the canonical domain convention of Bamler III. -/
abbrev supportedPairs (σ : ℕ → ℕ) (o : Option ℕ) :
    MetricFlowPair.{u} (o.elim (Iic (0 : ℝ)) (fun i => E.window (σ i))) :=
  match o with
  | none => Q
  | some i => ofConjugateHeatFlowSupport (E.slabMeasure (σ i))

abbrev sourceFlows (o : Option ℕ) : MetricFlow.{u} (E.supportedPairs id o).times :=
  match o with
  | none => Q.flow
  | some i => E.slabFlow i

/-- The physical correspondence with the precise source domain indexing of the atlas theorem. -/
def sourceCorrespondence : Correspondence.{u,u} E.sourceFlows (Iic (0 : ℝ)) where
  Space := E.physicalCorrespondence.Space
  metric := E.physicalCorrespondence.metric
  times := E.physicalCorrespondence.times
  subset_ambient := E.physicalCorrespondence.subset_ambient
  subset_domain := by intro o; cases o <;> exact E.physicalCorrespondence.subset_domain _
  embedding := fun o => match o with
    | none => E.physicalCorrespondence.embedding none
    | some i => E.physicalCorrespondence.embedding (some i)
  isometry_embedding := by intro o; cases o <;> exact E.physicalCorrespondence.isometry_embedding _

theorem sourceCorrespondence_tendsto (a b : ℝ) (hab : Icc a b ⊆ Iic (0 : ℝ)) :
    Tendsto (fun i => (E.sourceCorrespondence.restrictTime
      (inter_subset_left : Iic (0 : ℝ) ∩ Icc a b ⊆ Iic (0 : ℝ))).fDistanceWithin
        (some i) none (E.slabMeasure i) Q.conjugate ∅) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (E.physicalCorrespondence_tendsto a b hab) (Eventually.of_forall fun _ => bot_le)
  apply Eventually.of_forall
  intro i
  apply le_fDistanceWithin
  intro r D
  exact fDistanceWithin_le_of_comparison ⟨D.positive,D.exceptional,D.measurable_exceptional,
    D.exceptional_subset,D.retained,D.defined,D.coupling,D.isCoupling,D.volume_le,D.kernel_cost_le⟩

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
