/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.NativePacking
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.PackingHausdorff
import RicciFlow.CheegerNaber2015.Stratification.Closed
import RicciFlow.CheegerNaber2015.Stratification.OriginalTubeTheorem
import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.Geodesic

/-! Packing on actual pointed noncollapsed Ricci limits in Definition 7.2. -/

noncomputable section
open Set MeasureTheory Metric Manifold
open scoped NNReal ENNReal ContDiff Manifold MeasureTheory
universe u
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The limiting quantitative stratum at all scales up to one has Hausdorff dimension
at most its rank on the inner half-ball of a noncollapsed pointed Ricci limit. -/
theorem dimH_quantitativeStratum_limit_le {n : ℕ} (hn : 0 < n) {v ε : ℝ}
    (hv : 0 < v) (hε : 0 < ε) (k : ℕ) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (o : ∀ i, M i) (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    (hvol : letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      ∀ i, v ≤ (riemannianVolumeMeasure (𝓡 n) (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 1))
    {X : Type u} [MetricSpace X] [ProperSpace X] (p : X)
    (hlim : letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p) :
    dimH (quantitativeStratum k ε 0 X ∩ closedBall p (1 / 2 : ℝ)) ≤ k := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  have hK := (isCompact_closedBall p (1 / 2 : ℝ)).inter_left
    (isClosed_quantitativeStratum
      (exists_geodesic_of_complete_riemannian_pointed_limit M g hg o p hlim)
      k ε 0)
  apply dimH_le
  intro d hd
  by_contra! hd'
  have hk : (k : ℝ) < (d : ℝ) := by exact_mod_cast hd'
  obtain ⟨D, _, H⟩ := exists_quantitative_stratum_limit_packing.{u} hn hv hε (sub_pos.mpr hk)
  have hm := hausdorffMeasure_le_of_compact_packing hK (D := D) (d := (d : ℝ))
    (show 0 ≤ (d : ℝ) from d.property) (by
    intro r hr hr₁ F hF hsep
    have hc := H k M g hg o hRic hvol p hlim hr hr₁ (fun i : F => (i : X))
      (fun i => ⟨quantitativeStratum_mono_radius k ε r.property (hF i.property).1,
        (hF i.property).2⟩)
      hsep
    simpa only [Fintype.card_coe, add_sub_cancel] using hc)
  exact (ne_of_lt (hm.trans_lt ENNReal.ofReal_lt_top)) hd

end DifferentialGeometry
