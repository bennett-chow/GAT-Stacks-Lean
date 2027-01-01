/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedAtlasTimes
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartSliceDensity

/-! # Open dense round points tracked by the original positive-radius charts -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open DifferentialGeometry Bamler.SmoothFlow
open scoped Topology Manifold ContDiff NNReal ENNReal
namespace BryantBlueprint
universe u
variable {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}

theorem RoundSliceMarking.isOpenEmbedding {T : ℝ} (θ : RoundSliceMarking V T) :
    Topology.IsOpenEmbedding θ.equiv := by
  let : ConnectedSpace RoundLink := by
    apply isConnected_iff_connectedSpace.mp
    apply isConnected_sphere
    · rw [← Module.finrank_eq_rank]
      simp [Euc]
    · norm_num
  let G := SmoothRiemannianMetric.toPseudoMetricSpace (cylinderSliceMetric ⟨T,θ.neg⟩)
  let : PseudoEMetricSpace RoundCylinder := G.toPseudoEMetricSpace
  let E : V.flow.Slice ⟨T,θ.mem⟩ ≃ᵢ RoundCylinder := ⟨θ.equiv,fun x y => (θ.metric x y).symm⟩
  exact E.toHomeomorph.isOpenEmbedding

/-- The marking of a genuine regular chart point with an interior time on
its carrier interval. These are the points eligible for simultaneous tracking. -/
def interiorTrackedPoints {ι : Type*} (Φ : ι → V.flow.RegularChart) {T : ℝ}
    (θ : RoundSliceMarking V T) : Set RoundCylinder :=
  {x | ∃ i, ∃ hi : (Φ i).times ∈ 𝓝 T, ∃ p,
    θ.equiv ((Φ i).slice ⟨T,mem_of_mem_nhds hi⟩ p) = x}

theorem isOpen_interiorTrackedPoints {ι : Type*} (Φ : ι → V.flow.RegularChart) {T : ℝ}
    (θ : RoundSliceMarking V T) (hc : IsLeftAccumulationTime V.times T) :
    IsOpen (interiorTrackedPoints Φ θ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨i,hi,p,rfl⟩ := hx
  let t : (Φ i).times := ⟨T,mem_of_mem_nhds hi⟩
  let f := θ.equiv ∘ (Φ i).slice t
  have ho : IsOpen (range f) := (θ.isOpenEmbedding.isOpenMap.comp
    ((Φ i).isOpenEmbedding_slice_of_leftAccumulation t hc).isOpenMap).isOpen_range
  exact mem_of_superset (ho.mem_nhds (mem_range_self p)) (fun y ⟨p,hp⟩ => ⟨i,hi,p,hp⟩)

private theorem ae_interior_of_ordConnected (U : Set ℝ) (hU : U.OrdConnected) :
    ∀ᵐ T : ℝ, T ∈ U → U ∈ 𝓝 T := by
  filter_upwards [volume.ae_ne (sInf U),volume.ae_ne (sSup U)] with T hl hr hT
  have h₁ : ∃ x ∈ U, x < T := by
    by_contra! hn
    exact hl (IsLeast.csInf_eq ⟨hT,fun x hx => hn x hx⟩).symm
  have h₂ : ∃ y ∈ U, T < y := by
    by_contra! hn
    exact hr (IsGreatest.csSup_eq ⟨hT,fun y hy => hn y hy⟩).symm
  obtain ⟨x,hx,hxT⟩ := h₁
  obtain ⟨y,hy,hyT⟩ := h₂
  exact mem_of_superset (Ioo_mem_nhds hxT hyT) (Ioo_subset_Icc_self.trans (hU.out hx hy))

namespace PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- At almost every negative time the charts of the actual closed-flow
radius atlas track an open dense subset of the whole round metric slice,
for every distance identification of that slice. -/
theorem RadiusAtlas.ae_open_dense_interiorTrackedPoints (D : B.RadiusAtlas p)
    (hc : (ofConjugateHeatFlowSupport μ).flow.IsHConcentrated (bamlerHn 4)) :
    let Φ := fun j => (D.chart j).lim
    ∀ᵐ T : ℝ, T < 0 → ∀ θ : RoundSliceMarking (ofConjugateHeatFlowSupport μ) T,
      IsOpen (interiorTrackedPoints Φ θ) ∧ Dense (interiorTrackedPoints Φ θ) := by
  intro Φ
  let := D.countable
  have hgood (j : D.chartIndex) := ae_interior_of_ordConnected (Φ j).times (Φ j).ordConnected_times
  filter_upwards [D.ae_dense_slice hc,ae_all_iff.mpr hgood] with T hd ht hneg θ
  have hacc : IsLeftAccumulationTime (Iic (0:ℝ)) T := by
    apply isLeftAccumulationTime_of_Ioo_subset (show T-1 < T by linarith)
    intro s hs
    exact (hs.2.trans hneg).le
  refine ⟨isOpen_interiorTrackedPoints Φ θ hacc,?_⟩
  have H := θ.equiv.surjective.denseRange.dense_image θ.isOpenEmbedding.continuous (hd θ.mem hneg)
  apply H.mono
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨j,⟨⟨z,s⟩,he⟩⟩ := mem_iUnion.mp hy
  have hst : (s : ℝ) = T := congrArg (fun x => (MetricFlow.SpaceTime.time x : ℝ)) he
  obtain ⟨s,hs⟩ := s
  dsimp at hst
  subst s
  exact ⟨j,ht j hs,z,congrArg θ.equiv (eq_of_heq (MetricFlow.SpaceTime.mk.inj he).2)⟩

end PhysicalSourceSlabs
end BryantBlueprint
