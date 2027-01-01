/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.ExteriorPoint
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.VanishingDefect
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialPotential

/-! Smooth squared-distance potentials on every fixed relative ball of a pinched sequence. -/

noncomputable section

open Manifold Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Connection Geometry.Operator Integral.Measure Integral.L2 Analysis
  Analysis.Parabolic.TensorSpectral

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- Along a genuinely pinched sequence, original squared distance admits smooth constant-
Laplacian replacements with vanishing normalized L² errors in both value and gradient.
The statement holds at every fixed relative radius, including when volume density is small. -/
theorem exists_radial_poisson_potentials_of_pinching (hn : 2 ≤ n)
    (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-((n - 1 : ℕ) : ℝ))) (x : ∀ i, M i)
    {t L δ : ℕ → ℝ} (ht : ∀ i, 0 < t i) (htlim : Tendsto t atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδlim : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (x i) (L i * t i) -
      logVolumeRatio (g i) 1 (x i) (t i / L i) ≤ δ i)
    {R : ℝ} (hR : 0 < R) :
    let r := fun i => t i * R
    let c := fun i => 2 * (n : ℝ) + 2 * ((n - 1 : ℕ) : ℝ) * (2 * r i)
    let K := fun i => 4 + 2 * c i * (1 + 16 / annularCutoffForcing n)
    let U := fun i => riemannianBallOf (g i) (x i) (r i)
    let μ := fun i => riemannianVolumeMeasure (𝓡 n) (M i) (g i)
    let d₂ := fun i (y : M i) => (riemannianEDistOf (g i) (x i) y).toReal ^ 2
    let F := fun i (b : M i → ℝ) (y : M i) =>
      (g i).inner y (gradFun (g i) b y - gradFun (g i) (d₂ i) y)
        (gradFun (g i) b y - gradFun (g i) (d₂ i) y)
    ∃ b : ∀ i, M i → ℝ, (∀ᶠ i in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (b i) (U i) ∧
      (∀ y ∈ U i, laplacian (LeviCivita (g i)) (g i) (b i) y = c i ∧
        |b i y| ≤ (4 + K i) * (r i) ^ 2) ∧
      IntegrableOn (fun y => (b i y - d₂ i y) ^ 2) (U i) (μ i) ∧
      IntegrableOn (F i (b i)) (U i) (μ i)) ∧
      Tendsto (fun i => (∫ y in U i, (b i y - d₂ i y) ^ 2 ∂μ i) /
        ((r i) ^ 4 * (μ i).real (U i))) atTop (𝓝 0) ∧
      Tendsto (fun i => (∫ y in U i, F i (b i) y ∂μ i) /
        ((r i) ^ 2 * (μ i).real (U i))) atTop (𝓝 0) := by
  classical
  intro r c K U μ d₂ F
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (show n ≠ 0 by omega)⟩
  let s := fun i => 2 * r i
  let V := fun i => riemannianBallOf (g i) (x i) (s i)
  let χ := fun i => quadraticBallCutoff (g i) (x i) (s i)
  let C := 2 + 16 / annularCutoffForcing n
  have hs (i : ℕ) : t i * (2 * R) = s i := by dsimp [s, r]; ring
  have hr (i : ℕ) : 0 < r i := mul_pos (ht i) hR
  obtain ⟨z, hz, hre, hdef⟩ := exists_radial_tests_tendsto_zero_defect_of_pinching M
    (by omega) g hg hRic x ht htlim hL hδlim hpin (show 0 < 2 * R by positivity)
  simp only [hs] at hz hre hdef
  let D := fun i => c i * (∫ y, χ i y ∂μ i) - ‖tensorCovGradL2Compl (g i) 0 0 (z i)‖ ^ 2
  change Tendsto (fun i => D i / (s i ^ 2 * (μ i).real (V i))) atTop (𝓝 0) at hdef
  have vol (i : ℕ) : 0 < (μ i).real (U i) :=
    riemannianBall_volume_real_pos (g i) (hg i) (x i) (hr i)
  have volV (i : ℕ) : 0 < (μ i).real (V i) :=
    riemannianBall_volume_real_pos (g i) (hg i) (x i) (by dsimp [s]; positivity [hr i])
  have hvol := tendsto_ball_volume_ratio_of_pinched_window M (by omega) g hg hRic x ht htlim
    hL hδlim hpin hR (show 0 < 2 * R by positivity)
  simp only [hs] at hvol
  have hrlim : Tendsto r atTop (𝓝 0) := by simpa [r] using htlim.mul_const R
  have hK : Tendsto K atTop (𝓝 (4 + 2 * (2 * (n : ℝ)) * (1 + 16 / annularCutoffForcing n))) := by
    have hc := (((hrlim.const_mul 2).const_mul (2 * ((n - 1 : ℕ) : ℝ))).const_add (2 * (n : ℝ)))
    simpa only [mul_zero, add_zero, c, K] using
      (((hc.const_mul 2).mul_const (1 + 16 / annularCutoffForcing n)).const_add 4)
  let E₀ := fun i => K i * D i / (r i ^ 2 * (μ i).real (U i))
  have hE : Tendsto E₀ atTop (𝓝 0) := by
    have hh := (((hK.mul_const 4).mul hvol).mul hdef)
    rw [mul_zero] at hh
    apply hh.congr
    intro i
    change K i * 4 * ((μ i).real (V i) / (μ i).real (U i)) *
      (D i / (s i ^ 2 * (μ i).real (V i))) = E₀ i
    dsimp only [s, E₀]
    field_simp [(hr i).ne', (vol i).ne', (volV i).ne']
    ring
  have anchor := eventually_exists_distant_point_of_pinched_window M (by omega) g hg hRic x ht
    htlim hL hδlim hpin (show 0 < 6 * R by positivity)
  let good (i : ℕ) (b : M i → ℝ) := ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ b (U i) ∧
    (∀ y ∈ U i, laplacian (LeviCivita (g i)) (g i) b y = c i ∧ |b y| ≤ (4 + K i) * r i ^ 2) ∧
    IntegrableOn (fun y => (b y - d₂ i y) ^ 2) (U i) (μ i) ∧
    (∫ y in U i, (b y - d₂ i y) ^ 2 ∂μ i) ≤ C * r i ^ 2 * (K i * D i) ∧
    IntegrableOn (F i b) (U i) (μ i) ∧ (∫ y in U i, F i b y ∂μ i) ≤ K i * D i
  have hall : ∀ᶠ i in atTop, ∃ b, good i b := by
    filter_upwards [anchor, hrlim.eventually (gt_mem_nhds (by norm_num : 0 < (1 : ℝ) / 4))]
      with i ha hi
    obtain ⟨y, hy⟩ := ha
    have H := exists_squared_distance_poisson_potential (g i) (hg i)
      (show 2 ≤ Module.finrank ℝ (Euc n) by simpa using hn)
      (by simpa only [finrank_euclideanSpace_fin] using hRic i) (x i) y (hr i) hi.le
      (by simpa only [r, mul_left_comm] using hy) (z i) (hz i) (hre i)
    simpa only [finrank_euclideanSpace_fin] using H
  let b (i : ℕ) : M i → ℝ := if hi : ∃ b, good i b then hi.choose else 0
  have hb : ∀ᶠ i in atTop, good i (b i) :=
    hall.mono fun i hi => by simpa only [b, dite_eq_left hi] using hi.choose_spec
  refine ⟨b, hb.mono (fun i h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩), ?_, ?_⟩
  · apply squeeze_zero' (Eventually.of_forall fun _ => div_nonneg
      (integral_nonneg fun _ => sq_nonneg _) (by positivity)) _ (by
        simpa only [mul_zero] using hE.const_mul C)
    filter_upwards [hb] with i hi
    calc
      _ ≤ C * r i ^ 2 * (K i * D i) / (r i ^ 4 * (μ i).real (U i)) :=
        div_le_div_of_nonneg_right hi.2.2.2.1 (by positivity)
      _ = C * E₀ i := by dsimp only [E₀]; field_simp [(hr i).ne', (vol i).ne']
  · apply squeeze_zero' (Eventually.of_forall fun i => div_nonneg (integral_nonneg
      fun y => metric_inner_self_nonneg (g i) y _) (by positivity)) _ hE
    exact hb.mono fun i hi => div_le_div_of_nonneg_right hi.2.2.2.2.2 (by positivity)

end DifferentialGeometry
