import RicciFlow.CheegerNaber2015.EffectiveRegularity.Minkowski.LimitCovers

/-! Cheeger–Naber Theorem 1.4, both Hausdorff and local upper Minkowski dimensions. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal NNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The genuine singular set in a noncollapsed bounded-Ricci limit has Hausdorff and
local upper Minkowski dimension at most n−4. The latter estimate applies to every
compact part through uniform polynomial covers. Regular points have positive
C¹,α harmonic radius and only Euclidean tangents. -/
theorem singularLocus_codimension_four {n : ℕ} (hn : 4 ≤ n)
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {v : ℝ} (hv : 0 < v)
    (hRic : ∀ i y, Real.sqrt (normSq0S (g i) y 2 (metricRicciAt (g i) y)) ≤ ((n - 1 : ℕ) : ℝ))
    {X : Type} [MetricSpace X] [ProperSpace X] (o : X) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → TendstoPointedGromovHausdorff M p o →
      dimH (singularLocus n X) ≤ (n - 4 : ℕ) ∧
      localUpperMinkowskiDimension (singularLocus n X) ≤ (n - 4 : ℕ) ∧
      singularLocus n X = singularStratum (n - 4) X ∧
      ∀ x ∉ singularLocus n X, 0 < holderHarmonicRadius n x ∧ IsEuclideanRegularPoint n x := by
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  obtain ⟨he, hH, hreg⟩ := dimH_singularLocus_le_codimension_four hn M g hg p hv hRic o hvol hlim
  refine ⟨hH, ?_, he, hreg⟩
  apply localUpperMinkowskiDimension_le_of_halfBall_covers
  intro x d hd
  obtain ⟨φ, _, q, hq, hrec⟩ := hlim.exists_recentered_subsequence x
  obtain ⟨w, hw, hV⟩ := exists_lower_unit_volume_at_bounded_distance.{0} (by omega : 0 < n)
    (show 0 ≤ dist x o + 2 by positivity) hv
  obtain ⟨C, hC, H⟩ := exists_singularLocus_halfBall_cover_bound hn hw (sub_pos.mpr hd)
  have hvol' (i : ℕ) := hV (g (φ i)) (hg (φ i)) (p (φ i)) (q i) (hq i)
    (ricciBoundedBelow_of_metricRicci_norm_le _ _ (hRic (φ i))) (hvol (φ i))
  have h := H (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) q
    (fun i => hRic (φ i)) (fun i => (ENNReal.ofReal_le_iff_le_toReal
      (riemannianBall_volume_ne_zero_ne_top (g (φ i)) (hg (φ i)) (q i) zero_lt_one).2).mp (hvol' i))
    x hrec
  exact ⟨C, hC, by simpa only [add_sub_cancel] using h⟩

end DifferentialGeometry
