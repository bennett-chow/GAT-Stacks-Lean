/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Dimension.LimitPacking
import RicciFlow.CheegerNaber2015.Stratification.OriginalTubeTheorem
import RicciFlow.CheegerNaber2015.CodimensionTwo.Noncollapse
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.Geodesic

/-! Packing on actual pointed noncollapsed Ricci limits in Definition 7.2. -/

noncomputable section
open Set MeasureTheory Metric Manifold
open scoped NNReal ENNReal ContDiff Manifold
universe u
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- One packing constant for all ranks, all scales, and all noncollapsed pointed limits.
The hypotheses use the original complete smooth metrics, Ricci tensors and volumes. -/
theorem exists_quantitative_stratum_limit_packing {n : ℕ} (hn : 0 < n) {v ε η : ℝ}
    (hv : 0 < v) (hε : 0 < ε) (hη : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℕ) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
      [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
      [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (_hg : ∀ i, RiemannianMetricComplete (g i))
      (o : ∀ i, M i), (∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) →
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, v ≤ (riemannianVolumeMeasure (𝓡 n) (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 1)) →
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace (𝓡 n) (M i)
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      ∀ {X : Type u} [MetricSpace X] [ProperSpace X] (p : X),
      TendstoPointedGromovHausdorff M o p → ∀ {r : ℝ≥0}, 0 < r → r ≤ 1 →
      ∀ {ι : Type u} [Fintype ι] (y : ι → X),
      (∀ j, y j ∈ quantitativeStratum k ε r X ∩ closedBall p (1 / 2 : ℝ)) →
      (Pairwise fun i j => 4 * (r : ℝ) ≤ dist (y i) (y j)) →
      (Fintype.card ι : ℝ) * (r : ℝ) ^ ((k : ℝ) + η) ≤ D := by
  obtain ⟨C, hC, H⟩ := exists_quantitative_stratum_tube_bound.{u} hn hv (half_pos hε) hη
  let b := Real.exp (-2 * (n - 1 : ℕ)) / 4 ^ n * v
  have hb : 0 < b := mul_pos (div_pos (Real.exp_pos _) (by positivity)) hv
  refine ⟨C / b, div_pos hC hb, ?_⟩
  intro k M _ _ _ _ _ _ _ g hg o hRic
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  intro X _ _ p hlim r hr hr₁ ι _ y hy hsep
  have B (i : ℕ) (x : M i) (s : ℝ) : riemannianBallOf (g i) x s = ball x s := by
    ext z
    change edist x z < ENNReal.ofReal s ↔ dist z x < s
    rw [edist_lt_ofReal, dist_comm]
  apply hlim.stratum_packing (n := n) (fun i => riemannianVolumeMeasure (𝓡 n) (M i) (g i))
    hε hb hC.le
    (fun i => exists_constant_speed_path (g i) (hg i)) _ _ hr hr₁ y hy hsep
  · intro i
    rw [← B]
    exact H k (M i) (g i) (hg i) (hRic i) (o i) (hvol i)
  · intro i x hx s hs hs₁
    rw [← B] at hx ⊢
    have hv' := (ENNReal.ofReal_le_ofReal (hvol i)).trans ENNReal.ofReal_toReal_le
    have H' := volume_ball_lower_of_moving_center (g i) (hg i) (o i) hv'
      (by simpa using hRic i) hx (show 0 < (s : ℝ) from hs)
      (show (s : ℝ) ≤ 2 from (show (s : ℝ) ≤ 1 from hs₁).trans (by norm_num))
    rw [ENNReal.ofReal_mul hb.le]
    rw [ENNReal.ofReal_pow (show (0 : ℝ) ≤ (s : ℝ) from hs.le) n]
    simpa only [finrank_euclideanSpace_fin, movingCenterVolumeConstant, b,
      ENNReal.ofReal_mul (show 0 ≤ Real.exp (-2 * (n - 1 : ℕ)) / 4 ^ n by positivity)] using H'
end DifferentialGeometry
