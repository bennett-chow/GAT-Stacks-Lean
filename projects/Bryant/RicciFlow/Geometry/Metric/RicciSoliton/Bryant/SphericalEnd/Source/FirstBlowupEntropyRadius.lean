/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupRadiusAtlas
import RicciFlow.Bamler.Regularity.CanonicalEntropyRegularity

/-! # Entropy regularity for the actual first rescalings -/

noncomputable section
open Set Filter Function MeasureTheory Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure RicciFlow.Bamler.Volume
open RicciFlow.Bamler.Regularity
open scoped Topology NNReal ENNReal ContDiff Manifold
universe u
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t p l a b}
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
local notation "Q" => ofConjugateHeatFlowSupport ν


/-- A single dimensional entropy threshold turns a strictly positive marked gap
into a genuine original smooth convergence chart around the limit point. -/
theorem RadiusAtlas.exists_entropy_radius_test
    {q : (MetricFlowPair.ofConjugateHeatFlowSupport ν).flow.Slice ⟨b, B.greatest.1⟩}
    (D : B.RadiusAtlas ν q) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ z : (Q).flow.SpaceTime, (z.time : ℝ) < b →
      ∀ xs : ∀ i, (B.nativePairs B.rescaled ν D.1 (some i)).flow.SpaceTime,
        D.2.2.terminalCorrespondence.PointConvergesWithin (fun o => (extend z xs o).time)
          (fun o => (extend z xs o).point) {b} →
        ∀ r : ℝ, 0 < r → a < (z.time : ℝ)-r^2 →
          (∀ᶠ i in atTop, -ε ≤ pointedNashEntropy (B.metric (D.1 i))
            (B.normalizedKernel (D.1 i) (B.kernel (D.1 i)))
            (((xs i).time : ℝ)-r^2) (xs i).time (xs i).point.val) →
          ENNReal.ofReal (ε*r) ≤ D.2.2.radius z ∧
            ∃ i, z ∈ range (D.2.2.chart i).lim.toSpaceTime := by
  obtain ⟨ε,hε,hε1,hr⟩ := exists_canonical_entropy_regularity_scale.{u} 4 (by decide)
  refine ⟨ε,hε,hε1,?_⟩
  intro z hz xs hx r hpos hfloor hN
  let : PathConnectedSpace S.Space := S.pathConnectedSpace (t 0) (p 0)
  have hiff := D.2.2.point_iff id
  rw [Option.map_id] at hiff
  have hcomp : D.2.2.correspondence.PointConvergesWithin
      (fun o => (extend (P := B.nativePairs B.rescaled ν D.1) z xs o).time)
      (fun o => (extend (P := B.nativePairs B.rescaled ν D.1) z xs o).point) ∅ :=
    (hiff _ _).mp hx
  have ht : Tendsto (fun i => ((xs i).time : ℝ)) atTop (𝓝 (z.time : ℝ)) := hx.1
  have hlow := (ht.sub_const (r^2)).eventually (lt_mem_nhds hfloor)
  have hreg : interior B.interval.carrier ⊆ B.interval.regular := by
    change interior (Ioc a b) ⊆ Ioo a b
    rw [interior_Ioc]
  have hlim := D.2.2.point_limits z hz xs hcomp
  have hbound : ENNReal.ofReal (ε*r) ≤ D.2.2.radius z := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [hlow,hN] with i hi hNi
    apply hr S.Space _ (B.solution (D.1 i)) ordConnected_Ioc hreg (B.ricci _)
      _ (B.rescaled _) (xs i).point.val (xs i).time r hpos _ hNi
    exact fun s hs => ⟨lt_of_lt_of_le hi hs.1,hs.2.trans (xs i).time.2.2⟩
  have hm : z ∈ {x : (Q).flow.SpaceTime | (x.time : ℝ) < b ∧ 0 < D.2.2.radius x} :=
    ⟨hz,(ENNReal.ofReal_pos.mpr (mul_pos hε hpos)).trans_le hbound⟩
  exact ⟨hbound,mem_iUnion.mp (D.2.2.image.symm.subset hm)⟩

end BryantBlueprint.FirstBlowupSlab
