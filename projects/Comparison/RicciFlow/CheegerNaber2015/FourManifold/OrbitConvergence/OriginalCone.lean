import RicciFlow.CheegerNaber2015.FourManifold.OrbitConvergence.TipVolume
import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.OriginalCone

/-! Integer quantization of the original volume along convergence to a four-dimensional cone. -/
noncomputable section
open Set Metric Filter MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle
local notation "V" => EuclideanSpace ℝ (Fin 4)

/-- The integer is the order of the spherical link group in the original cone.
Convergence is on the supplied sequence, for its original Riemannian unit volumes. -/
theorem exists_tendsto_unit_volume_of_cone_limit
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) {Z : Type} [MetricSpace Z] [CompactSpace Z] :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone 0 Z) →
    ∃ m : ℕ, 0 < m ∧ m ≤ ⌊euclideanUnitBallVolume 4 / v⌋₊ ∧
      Tendsto (fun i => (riemannianVolumeMeasure (𝓡 4) (M i) (g i)).real
        (riemannianBallOf (g i) (p i) 1)) atTop (𝓝 (euclideanUnitBallVolume 4 / (m : ℝ))) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hGH
  obtain ⟨S,Q,_,_,_,hcard,F,hvtx,_⟩ := exists_bounded_round_group_of_cone_limit
    M g hg p hδ hRic hv hvol hGH
  let := deckFintype Q
  have hlim : TendstoPointedGromovHausdorff M p (orbitProjection Q.ρ.range 0) := by
    rw [← hvtx]
    exact hGH.map_target_isometryEquiv ((SplitCone.zeroIsometry Z).trans F)
  have hl (d : ℝ) (hd : 0 < d) : ∀ᶠ i in atTop, RicciBoundedBelow (g i) ((4 - 1 : ℕ) * (-d)) := by
    filter_upwards [hRic,hδ.eventually_lt_const (by positivity : 0 < 3 * d)] with i hi hi'
    have h := ricciBoundedBelow_of_metricRicci_norm_le (g i) (3 * d)
      (fun x => (hi x).trans hi'.le)
    convert h using 1
    norm_num
  refine ⟨Nat.card Q.Γ,Nat.card_pos,hcard,?_⟩
  rw [round_action_card_range Q,Nat.card_eq_fintype_card]
  exact tendsto_volume_at_flat_orbit_tip Q.ρ.range (round_action_range_free Q) M g hg p hl hlim

end DifferentialGeometry.FourManifold
