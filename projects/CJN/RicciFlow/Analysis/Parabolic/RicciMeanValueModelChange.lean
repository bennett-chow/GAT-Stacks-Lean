/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RicciParabolicMeanValue
import RicciFlow.Geometry.Operator.LaplacianModelChange
import RicciFlow.Geometry.Curvature.RicciModelChange
import DifferentialGeometry.Geometry.Metric.CompletenessPullback
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness
import DifferentialGeometry.Analysis.Integration.Measure.ModelChange
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-!
# Intrinsic mean-value estimates in arbitrary normed models

A continuous linear model equivalence transports the actual metric, Ricci
bound, distance, volume, joint smoothness and Levi-Civita Laplacian. The
nonnegative heat mean-value bound therefore holds for every finite-dimensional
normed model. The numerical factor is exactly the inner-product-model factor
after transport, with the original intrinsic half-ball volume.
-/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Parabolic
open Geometry.Operator Geometry.Connection Geometry.Riemannian Geometry.Riemannian.VolumeComparison
  Integral.Measure Moser
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same intrinsic numerical mean-value factor, for an arbitrary normed model. -/
def localRicciNormedMoserBoundFactor (g : SmoothRiemannianMetric I M) (o : M) (a τ p : ℝ) : ℝ :=
  let d := Module.finrank ℝ E + 2
  let n : ℝ := Module.finrank ℝ E
  let V := (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (1 / 2))
  let C := max 1 (2 * localRicciSobolevBound (Module.finrank ℝ E) (1 / 60) ^ 2 *
    V ^ (2 / (2 + 4 / n) - 1))
  let K := 256 * CutoffProfile.derivBound ^ 2 * ricciCutoffGapBound (Module.finrank ℝ E)
  let D := max 1 (4 * Energy.timeCutoffDerivConstant / (τ - a) + 10 * K + 1)
  Real.exp (∑' j, moserIterationCost (parabolicMoserDecay d)
    ((parabolicMoserDecay d * Real.log C + Real.log D) / p) (Real.log 16 / p) j)

theorem local_ricci_normed_nonnegative_heat_mean_value
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
    {u : ℝ → M → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2) (J ×ˢ univ))
    (hnonneg : ∀ t ∈ J, ∀ x, 0 ≤ u t x)
    {a τ b p : ℝ} (haτ : a < τ) (hτb : τ ≤ b) (hp : 2 ≤ p)
    (hJab : Icc a b ⊆ J)
    (hheat : ∀ t ∈ Icc a b, ∀ x,
      deriv (fun s => u s x) t ≤ laplacian (LeviCivita g) g (u t) x) :
    ∀ t ∈ Ioo τ b, ∀ x ∈ riemannianBallOf g o (1 / 4), u t x ≤
      localRicciNormedMoserBoundFactor g o a τ p *
        (∫ s in a..b, ∫ y in riemannianBallOf g o (1 / 2),
          u s y ^ p ∂riemannianVolumeMeasure I M g) ^ (1 / p) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] F := (Module.finBasis ℝ E).equivFunL.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let I' := I.transContinuousLinearEquiv e
  let g' := g.transContinuousLinearEquiv e
  let Φ := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  let : IsManifold I' 1 M := IsManifold.of_le (I := I') (n := ∞) (by decide)
  let : T2Space (TangentBundle I' M) := inferInstance
  have hd : Module.finrank ℝ F = Module.finrank ℝ E := finrank_euclideanSpace_fin
  have hg' : RiemannianMetricComplete g' :=
    Geometry.Metric.riemannianMetricComplete_pullbackMetricCross hg Φ
  have hball (r : ℝ) : riemannianBallOf g' o r = riemannianBallOf g o r := by
    ext x
    change riemannianEDistOf (Diffeomorph.pullbackMetricCross g Φ) o x < ENNReal.ofReal r ↔ _
    rw [riemannianEDistOf_pullbackMetricCross]
    rfl
  have hμ : riemannianVolumeMeasure I' M g' = riemannianVolumeMeasure I M g :=
    riemannianVolumeMeasure_transContinuousLinearEquiv g e
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o 2)
      (-((Module.finrank ℝ F - 1 : ℕ) : ℝ)) := by
    rw [hball, hd]
    exact g.ricciBoundedBelowOn_transContinuousLinearEquiv e hRic
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod I') 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => u z.1 z.2) (J ×ˢ univ) := by
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I') (𝓘(ℝ, ℝ).prod I) ∞
        (fun z : ℝ × M => (z.1, Φ z.2)) :=
      contMDiff_fst.prodMk (Φ.contMDiff.comp contMDiff_snd)
    exact hu.comp hmap.contMDiffOn (fun _ hz => hz)
  have H := local_ricci_nonnegative_heat_mean_value g' hg' (by simpa only [hd] using hn)
    o hRic' hJ hu' hnonneg haτ hτb hp hJab (by
      intro t ht x
      have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := by
        rw [← contMDiffOn_univ]
        exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
          (fun _ _ => ⟨hJab ht, trivial⟩)
      rw [laplacian_transContinuousLinearEquiv g e (u t) (hs.of_le (by simp))]
      exact hheat t ht x)
  have hfactor : localRicciMoserBoundFactor g' o a τ p =
      localRicciNormedMoserBoundFactor g o a τ p := by
    unfold localRicciMoserBoundFactor localRicciNormedMoserBoundFactor
    rw [hd, hμ, hball]
  have hμ' : riemannianVolumeMeasure (I.transContinuousLinearEquiv e) M g' =
      riemannianVolumeMeasure I M g := hμ
  simpa only [hfactor, hμ', hball] using H
end DifferentialGeometry.Analysis.Parabolic
