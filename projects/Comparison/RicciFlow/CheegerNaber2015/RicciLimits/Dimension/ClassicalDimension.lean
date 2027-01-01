/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.ClassicalStrata
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.QuantitativeDimension
import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Noncollapse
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

/-- The classical Cheeger–Colding rank bound used in Section 2.1. The stratum is
defined by all subsequential tangent cones in the original pointed limit. -/
theorem dimH_singularStratum_limit_le {n : ℕ} (hn : 0 < n) {v : ℝ}
    (hv : 0 < v) (k : ℕ) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (o : ∀ i, M i) (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ)))
    (hvol : letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
        (riemannianBallOf (g i) (o i) 1))
    {X : Type u} [MetricSpace X] [ProperSpace X] (p : X)
    (hlim : letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p) :
    dimH (singularStratum k X) ≤ k := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let : Nonempty X := ⟨p⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  have hlocal (q : X) {ε : ℝ} (hε : 0 < ε) :
      dimH (quantitativeStratum k ε 0 X ∩ closedBall q (1 / 2 : ℝ)) ≤ k := by
    obtain ⟨φ, _, a, ha, H⟩ := hlim.exists_recentered_subsequence q
    obtain ⟨v', hv', Hv⟩ := exists_lower_unit_volume_at_bounded_distance.{u} hn
      (show 0 ≤ dist q p + 2 by positivity) hv
    apply dimH_quantitativeStratum_limit_le hn hv' hε k (fun i => M (φ i))
      (fun i => g (φ i)) (fun i => hg (φ i)) a (fun i => hRic (φ i)) _ q H
    intro i
    have hh := Hv (g (φ i)) (hg (φ i)) (o (φ i)) (a i) (ha i) (hRic (φ i)) (hvol (φ i))
    have hfin := (riemannianBall_volume_ne_zero_ne_top (g (φ i)) (hg (φ i)) (a i) zero_lt_one).2
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hh
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  let Q (i j : ℕ) := quantitativeStratum k (ε j) 0 X ∩
    closedBall (TopologicalSpace.denseSeq X i) (1 / 2 : ℝ)
  have hsub : singularStratum k X ⊆ ⋃ i, ⋃ j, Q i j := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_quantitativeStratum_of_mem_singularStratum
      (fun r hr hr₁ _ => exists_prescribed_rescaling_limit hn M g hg hRic o p x hlim r hr hr₁) hx
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt ha
    obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x
      (by norm_num : (0 : ℝ) < 1 / 2)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr
      ⟨j, quantitativeStratum_antitone_tolerance k hj.le 0 hax, hi.le⟩⟩
  apply (dimH_mono hsub).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro i
  rw [dimH_iUnion]
  exact iSup_le fun j => hlocal _ (show 0 < ε j by dsimp [ε]; positivity)

end DifferentialGeometry
