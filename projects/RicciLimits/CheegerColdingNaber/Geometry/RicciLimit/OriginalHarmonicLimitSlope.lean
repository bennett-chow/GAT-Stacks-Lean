/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.OriginalUnitEnergyMeanLimit
import CheegerColdingNaber.Geometry.Metric.IntrinsicRealizationExtension
import CheegerColdingNaber.Analysis.Sobolev.LipschitzMeanEnergy
import CheegerColdingNaber.Analysis.Elliptic.OriginalLipschitzHarmonicEnergyComparison

/-! Nondegeneracy of actual uniformly realized original harmonic functions. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A Lipschitz function uniformly approximating original CN harmonic functions
through actual isometric realizations of the closed unit balls has Lipschitz
constant at least one. The source competitors are constructed by Lipschitz
extension; their energy convergence is not assumed. -/
theorem one_le_lipschitz_of_original_harmonic_realization
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (κ : ℕ → ℝ) (hκ : ∀ i, 0 ≤ κ i) (hκzero : Tendsto κ atTop (𝓝 0))
    (hRic : ∀ i, ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-κ i)))
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i) (riemannianBallOf (g i) (o i) 2))
    (hharm : ∀ i x, x ∈ riemannianBallOf (g i) (o i) 2 →
      laplacian (LeviCivita (g i)) (g i) (u i) x = 0)
    {Z : Type*} [PseudoMetricSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    {F : Z → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ i x, |F (e i x) - u i x| ≤ δ i) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    (∀ i, IntegrableOn (fun x => (normGradSqFun (g i) (u i) x - 1) ^ 2)
      (riemannianBallOf (g i) (o i) 2) (riemannianVolumeMeasure I (M i) (g i))) →
    (∀ i, (∫ x in riemannianBallOf (g i) (o i) 2,
      (normGradSqFun (g i) (u i) x - 1) ^ 2 ∂riemannianVolumeMeasure I (M i) (g i)) ≤
      (κ i) ^ 2 * (riemannianVolumeMeasure I (M i) (g i)).real
        (riemannianBallOf (g i) (o i) 2)) →
    1 ≤ (L : ℝ) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  intro hGi hG
  choose f hf heq using fun i =>
    exists_intrinsic_lipschitz_extension_of_realization (g i) (e i) (he i) hF
  let energy (v : ∀ i, M i → ℝ) (i : ℕ) :=
    (∫ x in riemannianBallOf (g i) (o i) 1, normGradSqFun (g i) (v i) x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) 1)
  have hfE (i : ℕ) : energy f i ≤ (L : ℝ) ^ 2 :=
    normalized_integral_normGradSq_le_lipschitz_sq (g i) (hf i)
      (riemannianBall_volume_ne_zero_ne_top (g i) (hg i) (o i)
        (by norm_num : (0 : ℝ) < 1)).2
  have hgap := tendsto_original_lipschitz_harmonic_energy_positive_difference
    M g hg o hn κ hκ hκzero hRic f u (fun _ => L) hf hu hharm δ hδzero
    (fun i x hx => by
      have hxc : x ∈ riemannianClosedBallOf (g i) (o i) 1 := by
        exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal 1 from hx).le
      rw [heq i ⟨x, hxc⟩]
      exact hclose i ⟨x, hxc⟩)
    (sq_nonneg (L : ℝ)) hGi hG (Eventually.of_forall hfE)
  have hmean := tendsto_original_unit_ball_mean_energy M g hg o κ hκ hκzero hRic u hu hGi hG
  have hupper := (tendsto_const_nhds (x := (L : ℝ) ^ 2)).add hgap
  have hle : (1 : ℝ) ≤ (L : ℝ) ^ 2 + 0 :=
    le_of_tendsto_of_tendsto hmean hupper (Eventually.of_forall fun i => by
      have hh : energy u i - energy f i ≤ max 0 (energy u i - energy f i) := le_max_right _ _
      have hb := hfE i
      change energy u i ≤ (L : ℝ) ^ 2 + max 0 (energy u i - energy f i)
      linarith)
  nlinarith [L.coe_nonneg]
end DifferentialGeometry
