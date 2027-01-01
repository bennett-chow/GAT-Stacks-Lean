/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SublinearMixedHarmonicReferenceMean
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.HarmonicExteriorPoint

/-! Nondegenerate original harmonic energy supplies the exterior points for mixed constancy. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Positive limiting first-coordinate energy constructs all actual exterior
points internally. Sublinear original gradient bounds therefore give mixed
constancy about the same unit-ball mean, without an exterior-point supplier. -/
theorem tendsto_mixed_gram_error_about_unit_mean_zero_of_positive_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hqzero : Tendsto q atTop (𝓝 0))
    (G : ℝ → ℝ) (hG : ∀ R, 0 < R → 0 ≤ G R)
    (hsub : Tendsto (fun R => (G R) ^ 2 / R) atTop (𝓝 0))
    (f h : ∀ i, M i → ℝ) (c : ℝ) (hc : 0 < c)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f i) (riemannianBallOf (g i) (o i) (8 * R)) ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (h i) (riemannianBallOf (g i) (o i) (8 * R)) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        laplacian (LeviCivita (g i)) (g i) (f i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        laplacian (LeviCivita (g i)) (g i) (h i) x = 0) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        normGradSqFun (g i) (f i) x ≤ (G R) ^ 2) ∧
      (∀ x ∈ riemannianBallOf (g i) (o i) (8 * R),
        normGradSqFun (g i) (h i) x ≤ (G R) ^ 2)) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let w := fun i x => (g i).inner x (gradFun (g i) (f i) x) (gradFun (g i) (h i) x)
    (∀ R : ℝ, 0 < R → Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |normGradSqFun (g i) (f i) x - c|
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
      atTop (𝓝 0)) →
    ∀ r : ℝ, 0 < r →
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (normGradSqFun (g i) (w i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) ∧
      Tendsto (fun i => ∫⁻ x, ‖w i x - ∫ y, w i y
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) 1]‖ₑ ^ 2
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hosc
  apply tendsto_mixed_gram_error_about_unit_mean_zero_of_sublinear_gradient_bounds
    M g hg o hn q hq hqzero G hG hsub f h c ?_ hosc
  intro R hR
  have he := (hosc 1 (by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal c from ENNReal.ofReal_pos.mpr hc))
  filter_upwards [hgeom R hR, he] with i hi hei
  refine ⟨?_, hi⟩
  exact exists_exterior_point_of_local_harmonic_energy_oscillation
    (g i) (hg i) (o i) (by positivity : 0 < 8 * R) hc hi.2.1 hi.2.2.2.1 hei
end DifferentialGeometry
