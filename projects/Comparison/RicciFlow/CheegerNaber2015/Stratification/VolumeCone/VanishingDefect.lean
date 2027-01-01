/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.TentProfile
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.TentIntegral

/-! Vanishing normalized radial Laplacian defect along the original pinched volumes. -/

noncomputable section

open Manifold Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure Integral.L2 Analysis.Parabolic.TensorSpectral

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- Vanishing two-radius Bishop drop forces the normalized mass of the positive weak
Laplacian defect against a genuine H¹₀ radial test to vanish for every fixed relative radius. -/
theorem exists_radial_tests_tendsto_zero_defect_of_pinching (hn : 1 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (x : ∀ i, M i)
    {t L δ : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (x i) (L i * t i) -
      logVolumeRatio (g i) 1 (x i) (t i / L i) ≤ δ i)
    {R : ℝ} (hR : 0 < R) :
    let s := fun i => t i * R
    let μ := fun i => riemannianVolumeMeasure (𝓡 n) (M i) (g i)
    let U := fun i => riemannianBallOf (g i) (x i) (s i)
    let χ := fun i => quadraticBallCutoff (g i) (x i) (s i)
    let c := fun i => 2 * (n : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) * s i
    ∃ z : ∀ i, TensorH1Compl (g i) 0 0, (∀ i, z i ∈ scalarH10 (g i) (U i)) ∧
      (∀ i, (tensorH1ScalarLpNoncompact (g i) (z i) : M i → ℝ) =ᵐ[μ i] χ i) ∧
      Tendsto (fun i => (c i * (∫ y, χ i y ∂μ i) - ‖tensorCovGradL2Compl (g i) 0 0 (z i)‖ ^ 2) /
        ((s i) ^ 2 * (μ i).real (U i))) atTop (𝓝 0) := by
  intro s μ U χ c
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using Nat.ne_of_gt hn⟩
  have hs (i : ℕ) : 0 < s i := mul_pos (ht i) hR
  choose z hz hrep hE using fun i => exists_scalarH10_quadraticBallCutoff_energy (g i) (hg i)
    (x i) (hs i)
  refine ⟨z, hz, hrep, ?_⟩
  let A := fun i => (∫ y in U i, 1 - ((riemannianEDistOf (g i) (x i) y).toReal / s i) ^ 2
    ∂μ i) / (μ i).real (U i)
  have hA : Tendsto A atTop (𝓝 (2 / ((n : ℝ) + 2))) :=
    tendsto_average_radial_tent_of_pinched_window M hn g hg hRic x ht htlim hL hδlim hpin hR
  have hclim : Tendsto c atTop (𝓝 (2 * (n : ℝ))) := by
    have H := ((htlim.mul_const R).const_mul (2 * ((n - 1 : ℕ) : ℝ))).const_add (2 * (n : ℝ))
    simpa [c, s] using H
  have H := ((hclim.add_const 4).mul hA).sub_const 4
  have halg : (2 * (n : ℝ) + 4) * (2 / ((n : ℝ) + 2)) - 4 = 0 := by
    field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
    ring
  rw [halg] at H
  apply H.congr
  intro i
  have hv : 0 < (μ i).real (U i) := riemannianBall_volume_real_pos (g i) (hg i) (x i) (hs i)
  have hmass := integral_quadraticBallCutoff_eq (g i) (hg i) (x i) (hs i)
  change (c i + 4) * A i - 4 = _
  dsimp only [A]
  rw [hE i]
  change _ = (c i * (∫ y, χ i y ∂μ i) -
    4 * (s i ^ 2 * (μ i).real (U i) - ∫ y, χ i y ∂μ i)) / _
  change (∫ y, χ i y ∂μ i) = _ at hmass
  rw [hmass]
  field_simp [(hs i).ne', hv.ne']
  ring

end DifferentialGeometry
