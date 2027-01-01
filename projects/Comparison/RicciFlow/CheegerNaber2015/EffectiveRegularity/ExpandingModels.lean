import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.ModelBalls
import RicciFlow.CheegerNaber2015.ConeExclusion.Conclusion.OriginalLimit

/-! Rigidity for manifolds approximated on expanding balls by varying compact-link cones. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Curvature
  Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe v

/-- Under noncollapse and two-sided Ricci decay, expanding approximations by varying
models of rank at least n−3 force the manifolds and these same models to have a common
Euclidean subsequential limit. -/
theorem exists_euclidean_subsequence_of_codimension_three_expanding_models {n k : ℕ} (hn : 3 ≤ n)
    (hk : n - 3 ≤ k) (M : ℕ → Type) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ η i)
    {v₀ : ℝ} (hv : 0 < v₀) (Z : ℕ → Type v) [∀ i, MetricSpace (Z i)] [∀ i, CompactSpace (Z i)]
    {R ε : ℕ → ℝ} (hR : ∀ i, 0 < R i) (htop : Tendsto R atTop atTop) (hε : ∀ i, 0 ≤ ε i)
    (hzero : Tendsto ε atTop (𝓝 0)) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v₀ ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
    (∀ i, ∃ f : closedBall (SplitCone.vertex : SplitCone k (Z i)) (R i) →
      closedBall (p i) (R i), IsBasedBallApproximation (hR i).le f (ε i)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoPointedGromovHausdorff (fun i => M (φ i))
      (fun i => p (φ i)) (0 : Euc n) ∧
      TendstoPointedGromovHausdorff (fun i => SplitCone k (Z (φ i))) (fun _ => SplitCone.vertex)
        (0 : Euc n) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  intro hvol hf
  have hlow : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ (Euc n) - 1 : ℕ) : ℝ) * (-(1 ^ 2))) := by
    filter_upwards [hRic, hη.eventually_lt_const zero_lt_one] with i hi hi1
    have hd : (1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 1 ≤ n-1 by omega)
    simpa using ricciBoundedBelow_of_metricRicci_norm_le (g i) ((n - 1 : ℕ) : ℝ)
      (fun z => (hi z).trans (hi1.le.trans hd))
  obtain ⟨φ, hφ, X, dX, pX, o, hlim⟩ := exists_pointed_limit_of_eventual_ricci_lower
    M g hg p (q := 1) zero_le_one hlow
  have hmodel := hlim.of_expanding_based_ball_maps (q := fun i =>
    (SplitCone.vertex : SplitCone k (Z (φ i)))) (fun i => hR (φ i)) (htop.comp hφ.tendsto_atTop)
    (fun i => hε (φ i)) (hzero.comp hφ.tendsto_atTop) (fun i => hf (φ i))
  obtain ⟨W, dW, cW, E, _⟩ := SplitCone.exists_pointed_model_of_limit k (fun i => Z (φ i)) o hmodel
  have hK : IsKSymmetric k X := ⟨W, dW, cW, ⟨E⟩⟩
  obtain ⟨V, dV, cV, ⟨J⟩⟩ := hK.mono_rank hk
  obtain ⟨_, A, hA⟩ := round_link_and_euclidean_cone_of_codimension_three_split_limit
    (fun i => M (φ i)) (fun i => g (φ i)) hn (fun i => hg (φ i)) (fun i => p (φ i))
    (hη.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually hRic) hv (J o)
    (hφ.tendsto_atTop.eventually hvol) (hlim.map_target_isometryEquiv J)
  let e := J.trans A
  have he : e o = 0 := hA
  exact ⟨φ, hφ, he ▸ hlim.map_target_isometryEquiv e, he ▸ hmodel.map_target_isometryEquiv e⟩

end DifferentialGeometry
