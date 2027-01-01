import RicciFlow.Geometry.Metric.PointedLimitIsometry
import RicciFlow.CheegerNaber2015.CodimensionTwo.EuclideanVolume.FullRank
import RicciFlow.CheegerNaber2015.AlmostSplitting.PointedSplitting
import RicciFlow.CheegerNaber2015.AlmostSplitting.ScalarProductDistortion
import RicciFlow.CheegerNaber2015.VolumeScales.GeometryBound

/-! Sharp unit-ball volume convergence when the pointed limit is Euclidean. -/

noncomputable section
open Manifold Bundle Set Filter MeasureTheory Metric WithLp
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- Native sharp Euclidean volume convergence at a regular pointed limit.
No source-side volume normalization or source noncollapse assumption is needed. -/
theorem tendsto_unit_ball_volume_of_euclidean_pointed_limit
    {n : ℕ} (hn : 2 ≤ n) (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {κ : ℕ → ℝ} (hκ : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ) * κ i)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    TendstoPointedGromovHausdorff M p (0 : Euc n) →
    Tendsto (fun i => (riemannianVolumeMeasure (𝓡 n) (M i) (g i)).real
      (riemannianBallOf (g i) (p i) 1)) atTop (𝓝 (euclideanUnitBallVolume n)) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  intro hlim
  let e := IsometryEquiv.withLpProdUnique 2 (Euc n) PUnit.{1}
  have hprod : TendstoPointedGromovHausdorff M p (toLp 2 ((0 : Euc n), PUnit.unit.{1})) :=
    hlim.map_target_isometryEquiv e.symm
  let unitVolume := euclideanUnitBallVolume n
  let V (i : ℕ) := riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)
  let A (i : ℕ) := unitVolume * Real.exp (Real.sqrt |κ i| * (n - 1 : ℕ))
  have hu (i) : V i ≤ ENNReal.ofReal (A i) := by
    have hRi := RicciBoundedBelow.mono_deficit (le_abs_self _) (hRic i)
    have hcomp := (riemannianBallOf_volume_model_comparison (g i) (hg i) (-|κ i|)
      (by simpa only [finrank_euclideanSpace_fin, neg_mul, mul_neg] using hRi) (p i)
      zero_lt_one le_rfl (fun hp => (not_lt_of_ge (neg_nonpos.mpr (abs_nonneg _)) hp).elim)).2
    rw [finrank_euclideanSpace_fin] at hcomp
    apply hcomp.trans (ENNReal.ofReal_le_ofReal ?_)
    have hm := modelVolume_neg_le_euclidean_mul_exp n (abs_nonneg (κ i)) le_rfl zero_le_one
    simpa only [modelVolume_zero n 1 (by omega), one_pow, mul_one] using hm
  have hA : Tendsto A atTop (𝓝 unitVolume) := by
    have hzero : Tendsto (fun i => Real.sqrt |κ i|) atTop (𝓝 0) := by
      simpa only [abs_zero, Real.sqrt_zero] using hκ.abs.sqrt
    simpa only [A, Function.comp_apply, zero_mul, Real.exp_zero, mul_one] using
      (((Real.continuous_exp.tendsto _).comp
        (hzero.mul_const ((n - 1 : ℕ) : ℝ))).const_mul unitVolume)
  change Tendsto (fun i => (V i).toReal) atTop (𝓝 unitVolume)
  apply tendsto_order.mpr
  refine ⟨?_, ?_⟩
  · intro a ha
    let η := (unitVolume - a) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨δ, hδ, _, hvol⟩ := exists_full_rank_splitting_volume_tolerance.{u} n (by omega) hη
    have hsplit := eventually_splitting_of_tendstoPointedGromovHausdorff_product
      hn M g hg p PUnit.unit.{1} hκ hRic hprod (by norm_num : 0 < (2 : ℝ)) hδ
    filter_upwards [hsplit, hκ.eventually_lt_const hδ]
      with i hi hκi
    obtain ⟨u, h0, hu'⟩ := hi
    have hv := hvol (M i) (g i) (hg i) (p i) u (RicciBoundedBelow.mono_deficit hκi.le (hRic i))
      hu' h0
    have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hu i)
    have hreal : unitVolume - η ≤ (V i).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hfin).mp hv
    dsimp [η] at hreal; linarith
  · intro a ha
    filter_upwards [hA.eventually_lt_const ha] with i hi
    have hf : 0 ≤ A i := mul_nonneg (euclideanUnitBallVolume_pos _).le (Real.exp_pos _).le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu i)).trans_lt
      (by simpa only [ENNReal.toReal_ofReal hf] using hi)

end DifferentialGeometry
