/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Comparison.LocalMeasureRestriction
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.WeightedSingularScale

/-! Bounded singular scales give vanishing normalized mass at every radius. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A fixed upper bound for the actual weighted singular scales, vanishing
tolerances, expanding caps and locally bounded weights force normalized mass
to vanish on every fixed ball, including balls below the singular-scale bound.
The measures need not have densities with respect to Riemannian volume. -/
theorem tendsto_normalized_ball_measure_zero_of_weighted_singularScale_bound
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q : ℝ} (hq : 0 ≤ q)
    (hRic : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {J : Type*} (f : ∀ i, J → M i → ℝ)
    (δ cap : ℕ → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hδzero : Tendsto δ atTop (𝓝 0))
    (hcap : Tendsto cap atTop atTop) (S : ℝ)
    (hweights : ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ i in atTop, ∀ j, ∀ x ∈ riemannianBallOf (g i) (o i) R, f i j x ≤ A) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    ∀ V : ∀ i, J → Measure (M i),
      (∀ᶠ i in atTop, variationSingularScale (riemannianBallOf (g i) (o i)) (V i)
        (fun j => (riemannianVolumeMeasure I (M i) (g i)).withDensity
          (fun x => ENNReal.ofReal (f i j x))) (δ i) (cap i) ≤ S) →
      ∀ r : ℝ, 0 < r → ∀ j,
        Tendsto (fun i => (V i j).real (riemannianBallOf (g i) (o i) r) /
          (riemannianVolumeMeasure I (M i) (g i)).real
            (riemannianBallOf (g i) (o i) r)) atTop (𝓝 0) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro V hscale r hr j
  let T := max (S + 1) r
  have hrT : r ≤ T := le_max_right _ _
  have hT : 0 < T := hr.trans_le hrT
  have hST : S < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨A, hA, hbound⟩ := hweights T hT
  have hgeom : ∀ᶠ i in atTop, T < cap i ∧
      variationSingularScale (riemannianBallOf (g i) (o i)) (V i)
        (fun j => (riemannianVolumeMeasure I (M i) (g i)).withDensity
          (fun x => ENNReal.ofReal (f i j x))) (δ i) (cap i) < T ∧
      MeasurableSet (riemannianBallOf (g i) (o i) T) ∧
      riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) T) ≠ 0 ∧
      riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) T) ≠ (⊤ : ℝ≥0∞) ∧
      ∀ j, ∀ᵐ x ∂(riemannianVolumeMeasure I (M i) (g i)).restrict
        (riemannianBallOf (g i) (o i) T), f i j x ≤ A := by
    filter_upwards [hcap.eventually (eventually_gt_atTop T), hscale, hbound] with i hi hs hb
    have hU : IsOpen (riemannianBallOf (g i) (o i) T) :=
      isOpen_lt (continuous_riemannianEDist (g i) (o i)) continuous_const
    obtain ⟨hm0, hmfin⟩ := riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i) hT
    refine ⟨hi, hs.trans_lt hST, hU.measurableSet, hm0, hmfin, ?_⟩
    intro a
    filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
    exact hb a x hx
  obtain ⟨hfinite, hlimit⟩ := tendsto_variation_real_div_zero_of_weighted_singularScale
    (fun i => riemannianBallOf (g i) (o i)) V
    (fun i => riemannianVolumeMeasure I (M i) (g i)) f δ cap hδ hδzero hT hA hgeom j
  exact tendsto_normalized_ball_measure_zero_of_larger_ball M g hg o hq hr hrT
    (hRic T hT) (fun i => V i j) (hfinite.mono fun _ hi => hi.ne) hlimit
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
