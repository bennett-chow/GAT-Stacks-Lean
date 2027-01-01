/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomNash
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SupportedInteriorTangent
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusCoveredAtlas

/-! # A curvature-radius atlas on the infinitesimal tangent of a zero-radius point -/
noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Structure
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
variable (E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν))

/-- One countable smooth atlas and the curvature radius of the actual innermost Ricci slabs. -/
structure ZoomAtlas (p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩) where
  index : ℕ → ℕ
  strictMono : StrictMono index
  correspondence : Correspondence.{u,u} (fun o => (E.supportedPairs index o).flow) (Iic 0)
  converges : ConvergesWithinOnCompacts (E.supportedPairs index) correspondence ∅
  radius : (ofConjugateHeatFlowSupport ν).flow.SpaceTime → ℝ≥0∞
  continuous : ContinuousOn radius {z | (z.time : ℝ) < 0}
  point_limits : ∀ z : (ofConjugateHeatFlowSupport ν).flow.SpaceTime, (z.time : ℝ) < 0 →
    ∀ xs : ∀ i, (E.supportedPairs index (some i)).flow.SpaceTime,
    correspondence.PointConvergesWithin (fun o => (extend z xs o).time)
      (fun o => (extend z xs o).point) ∅ →
    Tendsto (fun i => curvatureRadius (E.slabSolution (index i)) (xs i).point.val (xs i).time)
      atTop (𝓝 (radius z))
  covers : HasTerminalSublevelCovers p radius
  terminalCorrespondence : Correspondence.{u,u} (fun o => (E.supportedPairs index o).flow) (Iic 0)
  setting : Setting (E.supportedPairs index) terminalCorrespondence {0} (bamlerHn 4)
  chartIndex : Type
  countable : Countable chartIndex
  chart : chartIndex → ConvergenceChart (E.supportedPairs index) terminalCorrespondence {0}
  image : (⋃ i, range (chart i).lim.toSpaceTime) = {z | 0 < radius z ∧ (z.time : ℝ) < 0}
  transitions : ∀ i j, TransitionsTendstoId (chart i) (chart j)
  heat : ∀ i j, HeatKernelPairTendsto (chart i) (chart j)
  timewise : ∀ i, TimewiseTendsto (chart i)

/-- The native original-closed-flow compactness and covering theorem applies to the
second zoom with the very same marked poles at which the entropy becomes constant. -/
theorem nonempty_zoomAtlas (hf : (ofConjugateHeatFlowSupport ν).flow.IsFutureContinuous)
    (hc : (ofConjugateHeatFlowSupport ν).flow.IsHConcentrated (bamlerHn 4))
    (hz : (ofConjugateHeatFlowSupport ν).HasSingletonSlice 0)
    (p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩) :
    Nonempty (E.ZoomAtlas p) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (R.time 0) (R.pole 0)
  obtain ⟨A,hA⟩ := E.exists_slab_entropy_floor
  have hT : IsGreatest (ofConjugateHeatFlowSupport ν).times 0 := ⟨mem_Iic.mpr le_rfl,fun _ h => h⟩
  have hl (u : ℝ) (hu : u ∈ (ofConjugateHeatFlowSupport ν).times) :
      ∃ s ∈ (ofConjugateHeatFlowSupport ν).times, s < u := by
    have h : u ≤ 0 := hu
    exact ⟨u-1,show u-1 ≤ 0 by linarith,by linarith⟩
  have hreg (i : ℕ) : interior (E.interval i).carrier ⊆ (E.interval i).regular := by
    change interior (Ioc _ _) ⊆ Ioo _ _
    rw [interior_Ioc]
  have hleft (i : ℕ) (u : ℝ) (hu : u ∈ E.window i) : ∃ s ∈ E.window i, s < u := by
    obtain ⟨s,hs,hsu⟩ := exists_between hu.1
    exact ⟨s,⟨hs,hsu.le.trans hu.2⟩,hsu⟩
  have hunit : ∀ᶠ i in atTop, (0 : ℝ)-1 ∈ E.window i := by
    filter_upwards [E.eventually_subset_window (0-1) 0 (fun _ h => h.2)] with i hi
    exact hi (left_mem_Icc.mpr (by norm_num))
  have hN : ∀ᶠ i in atTop, -(-A) ≤ pointedNashEntropy (E.slabSolution i).base.metric
      (E.zoomKernel i) (0-1) 0 (E.point i).val := by
    filter_upwards [hunit] with i hi
    exact (neg_neg A).le.trans (hA _ _ hi _ (E.greatest i).1 (by norm_num) _)
  have hnative : CanonicalOriginalRadiusCoveredAtlas.{u,u} 4 1 :=
    (canonicalSplittingRegularity_one 4).exists_canonical_original_radius_covered_atlas
  obtain ⟨r₀,C₀,hconst,main⟩ := hnative
  have h := main (M := fun _ => S.Space) G ν hf ordConnected_Iic hl hc E.slabSolution
    (fun _ => ordConnected_Ioc) hreg hleft E.slab_ricci E.slab_kernel hT E.greatest
    (τ₀ := 1) zero_lt_one hz hunit E.eventually_subset_window p (fun i => (E.point i).val)
    hN E.sourceCorrespondence E.sourceCorrespondence_tendsto
  obtain ⟨ρ,hρ,C,_,_,hC,_,_,_,rad,hr,_,hpos,hs,_,_,_,_,_,hcov,C',hset,_,ι,hι,
    chart,_,himage,_,htr,hheat,htime,_⟩ := h
  refine ⟨⟨ρ,hρ,C,hC,rad,hr,hs,?_,C',hset,ι,hι,chart,?_,htr,hheat,htime⟩⟩
  · intro m n
    let η : Ioi (0 : ℝ) := ⟨1/2,by norm_num⟩
    let params : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
      ((-A,⟨1,mem_Ioi.mpr zero_lt_one⟩),(n,m),η)
    refine ⟨r₀ params,(hconst params).1.1,C₀ params,?_⟩
    intro r hr
    have hb : 0 - ((m : ℝ≥0) : ℝ) - (η : ℝ)^2 ∈ (ofConjugateHeatFlowSupport ν).times := by
      change 0 - ((m : ℝ≥0) : ℝ) - (η : ℝ)^2 ≤ 0
      linarith [sq_nonneg (η : ℝ),NNReal.coe_nonneg (m : ℝ≥0)]
    exact hcov n m η hb r hr 5 (by norm_num) (show 0 - ((m : ℝ≥0) : ℝ) ≤ 0 by simp)
  · apply himage.trans
    ext z
    exact ⟨fun h => ⟨(hpos z h.2).2 h.1,h.2⟩,fun h => ⟨(hpos z h.2).1 h.1,h.2⟩⟩

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
