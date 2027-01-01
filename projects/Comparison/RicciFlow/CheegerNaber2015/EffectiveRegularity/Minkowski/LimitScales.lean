import RicciFlow.CheegerNaber2015.EffectiveRegularity.SymmetricScales
import RicciFlow.CheegerNaber2015.ConeExclusion.Conclusion.Hausdorff

/-! One tolerance excludes every symmetric scale at every nearby singular point of the limit. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The same quantitative tolerance works on every scale at every singular limit point
within the marked half-ball. This is stronger than inclusion in a countable union of strata. -/
theorem exists_uniform_singularLocus_subset_quantitativeStratum {n : ℕ} (hn : 4 ≤ n)
    {v : ℝ} (hv : 0 < v) : ∃ ε > 0, ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)]
      [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
      [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (_hg : ∀ i, RiemannianMetricComplete (g i))
      (p : ∀ i, M i),
      (∀ i y, Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ ((n - 1 : ℕ) : ℝ)) →
      letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
        fun _ => Manifold.metrizableSpace (𝓡 n) _
      letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
      (∀ i, ENNReal.ofReal v ≤
        riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (p i) 1)) →
      ∀ {X : Type} [MetricSpace X] [ProperSpace X] (o : X), TendstoPointedGromovHausdorff M p o →
        ∀ r : ℝ≥0, 0 < r → singularLocus n X ∩ closedBall o (1 / 2 : ℝ) ⊆
          quantitativeStratum (n - 4) ε r X := by
  obtain ⟨w, hw, hwvol⟩ := exists_lower_unit_volume_at_bounded_distance.{0} (by omega : 0 < n)
    (by norm_num : (0 : ℝ) ≤ 3) hv
  obtain ⟨ε, hε, a, ha, HA⟩ := exists_harmonic_radius_factor_at_symmetric_scales hn hw
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol X _ _ o hlim r hr x hx s hs hsymmetric
  have hs0 : 0 < s := hr.trans_le hs.1
  have hs₀ : 0 < (s : ℝ) := hs0
  obtain ⟨Z, dZ, cZ, hmodel⟩ := hsymmetric
  obtain ⟨φ, _, q, hq, hrec⟩ := hlim.exists_recentered_subsequence x
  have hG := exists_geodesic_of_complete_riemannian_pointed_limit M g hg p o hlim
  have hballs := hrec.tendsto_ghDistClosedBalls_of_radial_target (hG x) hs0
  have hclose : ∀ᶠ i in atTop, IsQuantitativelySymmetric ((n - 4) + 1) ε s (q i) := by
    filter_upwards [hballs.eventually_lt_const (mul_pos (half_pos hε) hs₀)] with i hi
    refine ⟨Z, dZ, cZ, ?_⟩
    have H := ghDistClosedBalls_triangle (q i) x (SplitCone.vertex : SplitCone ((n - 4) + 1) Z) s
    apply H.trans_lt
    linarith
  let t := (s : ℝ) / 2 / a
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have ht : 0 < t := div_pos (half_pos hs₀) ha₀
  have hfixed : ∀ᶠ i in atTop, HasEllipticChart (g (φ i)) (1 / 2) 2 (q i) t := by
    filter_upwards [hclose] with i hi
    have hD : dist (q i) (p (φ i)) ≤ 3 := (hq i).trans (by linarith [mem_closedBall.mp hx.2])
    have hV := hwvol (g (φ i)) (hg (φ i)) (p (φ i)) (q i) hD
      (ricciBoundedBelow_of_metricRicci_norm_le _ _ (hRic (φ i))) (hvol (φ i))
    have hself : q i ∈ riemannianBallOf (g (φ i)) (q i) 1 := by
      change riemannianEDistOf _ _ _ < _; rw [riemannianEDistOf_self]; norm_num
    have hb := HA _ (g (φ i)) (hg (φ i)) (q i) (hRic (φ i)) hV (q i) hself s hs0 hs.2 hi
    apply hasEllipticChart_of_lt_radius ht
    change ENNReal.ofReal ((s : ℝ) / 2 / a) < _
    rw [ENNReal.ofReal_div_of_pos ha₀, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
    apply (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr ha₀).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr
    simpa only [mul_comm] using hb
  apply hx.1
  intro Y _ _ y htang
  obtain ⟨e, _⟩ := exists_based_euclidean_tangent_of_frequently_harmonic_charts
    (fun i => M (φ i)) (fun i => g (φ i)) q ht hfixed.frequently x y htang hrec
  exact ⟨e⟩

end DifferentialGeometry
