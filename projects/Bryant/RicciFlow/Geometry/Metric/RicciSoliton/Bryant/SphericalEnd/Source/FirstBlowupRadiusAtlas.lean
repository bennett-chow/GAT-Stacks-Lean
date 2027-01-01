/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupCorrespondence
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupContinuity
import RicciFlow.Bamler.Structure.CanonicalOriginalRadiusCoveredAtlas

/-! # The first closed blowups have a genuine curvature radius and a converging chart atlas

The finite canonical tensors and the limiting supported flow share one sequence of
comparison maps. The atlas covers exactly the positive-radius part of the first limit. -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} (B : FirstBlowupSlab S t p l a b)
  {F : MetricFlow.{u} (Ioc a b)} (ν : F.ConjugateHeatFlow)
local notation "Q" => ofConjugateHeatFlowSupport ν

/-- Uniform entropy lower bound for the selected genuine first-blowup kernels. -/
def entropyFloor := B.exists_kernels.choose

/-- One selected family of positive closed heat kernels on the original physical slabs. -/
def kernel := B.exists_kernels.choose_spec.choose

theorem fundamental (n : ℕ) : IsEvolvingHeatKernel S.solution.family.metric (B.initial n)
    (B.terminal n) (B.kernel n) := B.exists_kernels.choose_spec.choose_spec.1 n

theorem rescaled (n : ℕ) : IsEvolvingHeatKernelOn (B.metric n) (Ioc a b)
    (B.normalizedKernel n (B.kernel n)) := B.exists_kernels.choose_spec.choose_spec.2.1 n

theorem entropy (n : ℕ) : ∀ u ∈ Ioc a b, ∀ v ∈ Ioc a b, u < v → ∀ x : S.Space,
    B.entropyFloor ≤ pointedNashEntropy (B.metric n) (B.normalizedKernel n (B.kernel n)) u v x :=
  B.exists_kernels.choose_spec.choose_spec.2.2 n

/-- Curvature-radius and chart data on an indexed atlas. The source radius is the
geometric quantity measured at each original spacetime point. -/
structure IndexedRadiusAtlas {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o))
    (sourceRadius : ∀ i : ℕ, (P (some i)).flow.SpaceTime → ℝ≥0∞)
    (hb : b ∈ (P none).times) (q : (P none).flow.Slice ⟨b, hb⟩) where
  correspondence : Correspondence.{u, u} (fun o => (P o).flow)
    (Ioc a b)
  converges : ConvergesWithinOnCompacts (P) correspondence ∅
  radius : (P none).flow.SpaceTime → ℝ≥0∞
  continuous : ContinuousOn radius {z | (z.time : ℝ) < b}
  point_limits : ∀ z : (P none).flow.SpaceTime, (z.time : ℝ) < b →
    ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
      correspondence.PointConvergesWithin (fun o => (extend z xs o).time)
        (fun o => (extend z xs o).point) ∅ →
      Tendsto (fun k => sourceRadius k (xs k))
        atTop (𝓝 (radius z))
  covers : ∀ A m : ℝ≥0, ∀ η : Ioi (0 : ℝ), b - (m : ℝ) - (η : ℝ)^2 ∈ (P none).times →
    ∃ ε : ℝ, 0 < ε ∧ ∃ D : ℝ, ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) ε →
      ∀ hbase : b - (m : ℝ) ∈ (P none).times,
      let V := {z : (P none).flow.SpaceTime | (z.time : ℝ) < b ∧ radius z ≤ (r : ℝ≥0∞)} ∩
        (P none).flow.parabolicNeighborhood ⟨⟨b, hb⟩,q⟩ A m 0 hbase
      ∃ c : Finset (P none).flow.SpaceTime, (c : Set _) ⊆ V ∧
        (c.card : ℝ) ≤ D * (r : ℝ) ^ (-5 - (η : ℝ)) ∧ ∀ z ∈ V, ∃ y ∈ c,
          ∃ h : (y.time : ℝ) - (r^2 : ℝ≥0) ∈ (P none).times, z ∈ (P none).flow.parabolicBall y r h
  terminalCorrespondence : Correspondence.{u, u} (fun o => (P o).flow)
    (Ioc a b)
  setting : Setting (P) terminalCorrespondence {b} (bamlerHn 4)
  point_iff : ∀ (θ : ℕ → ℕ) (t : ∀ o, (P (Option.map θ o)).times)
    (x : ∀ o, (P (Option.map θ o)).flow.Slice (t o)),
    (terminalCorrespondence.reindex (Option.map θ)).PointConvergesWithin t x {b} ↔
      (correspondence.reindex (Option.map θ)).PointConvergesWithin t x ∅
  chartIndex : Type
  countable : Countable chartIndex
  chart : chartIndex → ConvergenceChart (P) terminalCorrespondence {b}
  image : (⋃ i, range (chart i).lim.toSpaceTime) =
    {z : (P none).flow.SpaceTime | (z.time : ℝ) < b ∧ 0 < radius z}
  transitions : ∀ i j, TransitionsTendstoId (chart i) (chart j)
  heat : ∀ i j, HeatKernelPairTendsto (chart i) (chart j)
  timewise : ∀ i, TimewiseTendsto (chart i)

/-- The original curvature radius and the chart convergence along a common subsequence. -/
abbrev RadiusAtlas (q : (Q).flow.Slice ⟨b, B.greatest.1⟩) :=
  (index : ℕ → ℕ) ×' StrictMono index ×'
    IndexedRadiusAtlas (a := a) (B.nativePairs B.rescaled ν index)
    (fun i x => curvatureRadius (B.solution (index i)) x.point.val x.time) B.greatest.1 q

/-- Bamler's original radius compactness and codimension-one covers, on the *first*
closed-flow sequence. The scaled compact metrics, their kernels, and their marked
physical poles are all supplied by the recentered finite-time blowup data. -/
theorem nonempty_radiusAtlas (hH : (Q).flow.IsHConcentrated (bamlerHn 4))
    (hf : (Q).flow.IsFutureContinuous) (hpoint : (Q).HasSingletonSlice b)
    (q : (Q).flow.Slice ⟨b, B.greatest.1⟩)
    {D₀ : Correspondence.{u, u} (fun o => (sequenceFamily B.pair Q o).flow) (Ioc a b)}
    (hD : ConvergesWithin (sequenceFamily B.pair Q) D₀ ∅) : Nonempty (B.RadiusAtlas ν q) := by
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  let Y := B.entropyFloor
  let K := B.kernel
  have hK := B.fundamental
  have hKr := B.rescaled
  have hN := B.entropy
  obtain ⟨D,hD'⟩ := B.exists_fullFlow_correspondence hK hKr ν hD
  obtain ⟨τ,hτ,hτb⟩ := exists_between (sub_pos.mpr B.lower_lt)
  have hu : b-τ ∈ Ioc a b := ⟨by linarith,sub_le_self _ hτ.le⟩
  have hl (r : ℝ) (hr : r ∈ Ioc a b) : ∃ s ∈ Ioc a b, s < r := by
    obtain ⟨s,hs,hsr⟩ := exists_between hr.1
    exact ⟨s,⟨hs,hsr.le.trans hr.2⟩,hsr⟩
  have hreg : interior B.interval.carrier ⊆ B.interval.regular := by
    change interior (Ioc a b) ⊆ Ioo a b
    rw [interior_Ioc]
  have hc : CanonicalOriginalRadiusCoveredAtlas.{u, u} 4 1 :=
    (canonicalSplittingRegularity_one 4).exists_canonical_original_radius_covered_atlas
  obtain ⟨ε,A,hconst,main⟩ := hc
  have hNash : ∀ᶠ n : ℕ in atTop, -(-Y) ≤ pointedNashEntropy (B.solution n).base.metric
      (B.normalizedKernel n (K n)) (b-τ) b (B.physicalPole n) :=
    Eventually.of_forall fun n => by
      rw [neg_neg]
      exact hN n _ hu _ B.greatest.1 (sub_lt_self _ hτ) (B.physicalPole n)
  have h := main (M := fun _ => S.Space) F ν hf ordConnected_Ioc hl hH
    B.solution (fun _ => ordConnected_Ioc) (fun _ => hreg) (fun _ => hl) B.ricci hKr
    B.greatest (fun _ => B.greatest) (τ₀ := τ) hτ hpoint (Eventually.of_forall fun _ => hu)
    (fun _ _ h => Eventually.of_forall fun _ => h) q B.physicalPole hNash D hD'
  obtain ⟨ρ,hρ,C,_,_,hC,hi,hn,hcomp,r,hr,hzero,hpos,hs,_,_,_,_,_,hcover,
    C',hS,hiff,ι,hi',c,_,hcimage,_,htrans,hheat,htime,_⟩ := h
  refine ⟨⟨ρ,hρ,⟨C,hC,r,hr,hs,?_,C',hS,hiff,ι,hi',c,?_,htrans,hheat,htime⟩⟩⟩
  · intro L m η hm
    let arg : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) := ((-Y,⟨τ,hτ⟩),(L,m),η)
    refine ⟨ε arg,(hconst arg).1.1,A arg,?_⟩
    intro R hR hbase
    exact hcover L m η hm R hR 5 (by norm_num) hbase
  · apply hcimage.trans
    ext z
    exact ⟨fun h => ⟨h.2,(hpos z h.2).2 h.1⟩,fun h => ⟨(hpos z h.1).1 h.2,h.1⟩⟩

end BryantBlueprint.FirstBlowupSlab
