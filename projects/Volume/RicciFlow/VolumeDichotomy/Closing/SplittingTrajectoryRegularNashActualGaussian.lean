/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashBoundedHeatJets
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashNativeNormalizedProbability
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatProbability
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryEuclideanHeatConstant

/-! # Gaussian identification of the actual normalized native kernel limit -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.Euclidean
open scoped Topology NNReal ENNReal Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- The actual positive-age limit, normalized by its one fixed physical
inverse-Gram square root, is the ordinary Euclidean Gaussian. -/
theorem RegularNativeKernelBlowupLimit.normalized_eq_gaussian
    (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {H : ℝ≥0} (hH : F.IsHConcentrated H) (hai : F.IsAlmostAlwaysIntrinsic)
    {φ : F.RegularChart} {p : φ.Carrier} {t : φ.times} {r : ℕ → ℝ≥0}
    [Nontrivial φ.Coord] (B : RegularNativeKernelBlowupLimit φ p t r)
    {c d : ℝ} (hc : c ∈ φ.times) (hd : d ∈ φ.times)
    (hct : c < (t : ℝ)) (htd : (t : ℝ) < d)
    (hr : ∀ n, 0 < r n) (hlim : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0))
    {σ : ℝ} (hσ : 0 < σ) (x : φ.Coord) :
    B.kernelLimit σ (regularNativeGaussianNormalization φ p t x) = heatKernel σ x := by
  obtain ⟨u,dt,du,dd,hu,ht,hs,hs2,hheat⟩ := B.exists_bounded_heat_jets
  let A := (Tensor.Coordinates.chartGramMatrix (φ.metric t) p p)⁻¹
  have hA : A.PosDef := (regularNativeGramMatrix_posDef φ p t).inv
  let L := spdSqrtEquiv A hA
  let v := fun s => linPullBoundedContinuousFunction L (u s)
  let dv := fun s => linPullBoundedContinuousFunction L (dt s)
  let v1 := fun s => pullJet1 L (du s)
  let v2 := fun s => pullJet2 L (dd s)
  have hj := constant_diffusion_pullback_heat_jets A hA u dt du dd ht hs hs2 hheat
  have hv (s : ℝ) (h : 0 < s) (y : φ.Coord) :
      v s y = B.kernelLimit s (regularNativeGaussianNormalization φ p t y) :=
    hu s h (L y)
  obtain ⟨ν,hν,htrace⟩ :=
    B.exists_normalized_probability_rows hI hIl hH hai hc hd hct htd hr hlim
  have hvcont : ContinuousOn v (Ioi 0) := by
    intro s h
    exact (hj s h).1.continuousAt.continuousWithinAt
  have hvnonneg (s : ℝ) (h : 0 < s) (y : φ.Coord) : 0 ≤ v s y := by
    rw [hv s h y]
    exact B.nonnegative s h _
  have hvdensity (s : ℝ) (h : 0 < s) : (ν s : Measure φ.Coord) =
      volume.withDensity (fun y => ENNReal.ofReal (v s y)) := by
    simpa only [hv s h] using hν s h
  have heq := euclidean_heat_density_eq_gaussian_of_bounded_jets_and_dirac_trace
    ν (0 : φ.Coord) v dv v1 v2 hvcont
    (fun s h => (hj s h).1) (fun s h => (hj s h).2.1)
    (fun s h => (hj s h).2.2.1) (fun s h => (hj s h).2.2.2)
    hvnonneg hvdensity htrace hσ x
  simpa only [hv σ hσ x,sub_zero] using heq

end RicciFlow.VolumeDichotomy.Closing
