/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.AllCharts
import RicciFlow.CheegerNaber2015.CodimensionTwo.Conclusion.EuclideanPoint
import RicciFlow.CheegerNaber2015.CodimensionTwo.CircleRigidity.Noncollapse

/-! The low-dimensional singular locus is empty. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Every point of a noncollapsed pointed limit in positive dimension at most three has a
positive Hölder harmonic radius and only Euclidean tangent cones. -/
theorem singularLocus_empty_of_low_dimension {n : ℕ} (hn : 0 < n) (hn₃ : n ≤ 3)
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i) {v : ℝ} (hv : 0 < v)
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ ((n - 1 : ℕ) : ℝ))
    {X : Type} [MetricSpace X] [ProperSpace X] (p : X) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, ENNReal.ofReal v ≤
      riemannianVolumeMeasure (𝓡 n) (M i) (g i) (riemannianBallOf (g i) (o i) 1)) →
    TendstoPointedGromovHausdorff M o p →
      singularLocus n X = ∅ ∧
      ∀ x : X, 0 < holderHarmonicRadius n x ∧ IsEuclideanRegularPoint n x := by
  classical
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  intro hvol hlim
  have hreg (x : X) : 0 < holderHarmonicRadius n x ∧ IsEuclideanRegularPoint n x := by
    obtain ⟨τ, _, q, hd, hrec⟩ := hlim.exists_recentered_subsequence x
    obtain ⟨v', hv', HV⟩ := exists_lower_unit_volume_at_bounded_distance.{0}
      (by omega : 0 < n) (show 0 ≤ dist x p + 2 by positivity) hv
    obtain ⟨r, hr, hr₁, H⟩ := exists_uniform_harmonic_chart_of_dimension_le_three hn hn₃ hv'
    have hq (i : ℕ) : HasEllipticChart (g (τ i)) (1 / 2) 2 (q i) r := by
      let μ := riemannianVolumeMeasure (𝓡 n) (M (τ i)) (g (τ i))
      let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g (τ i))
      have hfin : μ (riemannianBallOf (g (τ i)) (q i) 1) ≠ ⊤ :=
        ((measure_mono (show riemannianBallOf (g (τ i)) (q i) 1 ⊆
          riemannianClosedBallOf (g (τ i)) (q i) 1 from fun y h =>
            (show riemannianEDistOf (g (τ i)) (q i) y < ENNReal.ofReal 1 from h).le)).trans_lt
          ((hg (τ i)).closedEBall_isCompact _ _).measure_lt_top).ne
      have hb := HV (g (τ i)) (hg (τ i)) _ _ (hd i)
        (ricciBoundedBelow_of_metricRicci_norm_le (g (τ i)) _ (hRic (τ i))) (hvol (τ i))
      have hvq : v' ≤ μ.real (riemannianBallOf (g (τ i)) (q i) 1) := by
        simpa only [measureReal_def, ENNReal.toReal_ofReal hv'.le] using ENNReal.toReal_mono hfin hb
      apply H _ (g (τ i)) (hg (τ i)) (q i) (hRic (τ i)) hvq (q i)
      change riemannianEDistOf _ _ _ < ENNReal.ofReal 1
      rw [riemannianEDistOf_self]; norm_num
    have hc := exists_holderHarmonicMetricChart_of_eventually_hasEllipticChart
      (fun i => M (τ i)) (fun i => g (τ i)) q (fun i => hRic (τ i)) hr hr₁
      (Eventually.of_forall hq) x hrec
    refine ⟨holderHarmonicRadius_pos_iff.mpr hc, fun Y _ _ y hY => ?_⟩
    obtain ⟨e, _⟩ := exists_based_euclidean_tangent_of_frequently_harmonic_charts
      (fun i => M (τ i)) (fun i => g (τ i)) q hr (Eventually.of_forall hq).frequently x y hY hrec
    exact ⟨e⟩
  exact ⟨Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hx (hreg x).2), hreg⟩

end DifferentialGeometry
