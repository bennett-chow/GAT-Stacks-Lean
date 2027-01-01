/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.OriginalInteriorWeakRecovery
import CheegerColdingNaber.MeasureTheory.CoordinateGreenDualEnergy
import CheegerColdingNaber.Geometry.RicciLimit.OriginalJointWeakGreen
import CheegerColdingNaber.Geometry.RicciLimit.OriginalInteriorGramError
import CheegerColdingNaber.Geometry.RicciLimit.OriginalHarmonicTestInputs

/-! Original harmonic balls construct interior recovery and joint weak Green coefficients. -/

universe v
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Original B8 harmonic geometry bounds every smooth-coordinate dual energy
by the actual minimal relaxed energy of an interior-supported limit function.
No separating-coordinate or smooth-core completeness assumption is required. -/
theorem original_b8_smooth_coordinate_dual_energy_le_relaxed_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1)
    {k : ℕ} (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i)
      (riemannianBallOf (g i) (o i) 8)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i) / 16))
    (q : ∀ i, M i → EuclideanSpace ℝ (Fin k))
    (hq : ∀ i, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ (q i)
      (riemannianBallOf (g i) (o i) 8))
    (hharm : ∀ i α x, x ∈ riemannianBallOf (g i) (o i) 8 →
      Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g i)) (g i)
        (fun y => q i y α) x = 0)
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z)
    {Q₀ : Z → EuclideanSpace ℝ (Fin k)} (hQ₀ : Continuous Q₀)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, ‖q i x - Q₀ (e i x)‖ < ε) :
    let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
    (∀ i α β, IntegrableOn (fun x =>
      ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y α) x)
        (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2)
      (riemannianBallOf (g i) (o i) 8) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i α β, (∫ x in riemannianBallOf (g i) (o i) 8,
      ((g i).inner x (Geometry.Operator.gradFun (g i) (fun y => q i y α) x)
        (Geometry.Operator.gradFun (g i) (fun y => q i y β) x) - if α = β then 1 else 0) ^ 2
          ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 8)) →
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) 1 zero_lt_one).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    ∀ f gmin : Lp ℝ 2 μ, IsMinimalRelaxedSlope μ f gmin →
    (∀ᵐ (y : L) ∂μ, r < dist p (y : Z) → f y = 0) →
    ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      2 * (-∫ y : L, f y * (∑ α,
        fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
          (Q₀ (y : Z)) (EuclideanSpace.single α 1)) ∂μ) -
        (∫ z, ∑ α, (fderiv ℝ ψ (Q₀ z) (EuclideanSpace.single α 1)) ^ 2
          ∂(ν : Measure Z)) ≤ ‖gmin‖ ^ 2 := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hGi hG hν hp f gmin hmin hfzero ψ hψ
  let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
  let : CompactSpace L := isCompact_iff_compactSpace.mp L.isCompact
  obtain ⟨a, F, K, hF, hFa, ha, u, hu, huc, hus, henergy,
      b, hbRep, hbNorm, hbTests, hd, σ, w, hσ, hw, hweak, hgreen⟩ :=
    exists_original_b8_interior_recovery_with_coordinate_green M g hg o hn hr
      (b₀ := (r + 1) / 2) (by linarith) (by linarith) κ hκ hκzero hRic q hq hharm
      e he L hL ν hνL p hQ₀ hclose hGi hG hν hp f gmin hmin hfzero
  exact coordinate_green_dual_energy_le (ν : Measure Z) μ (Subtype.val : L → Z)
    continuous_subtype_val hQ₀ f w hw hgreen hψ
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
