/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PinchedPotential
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.RadialCalibration
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.HessianBall

/-! Vanishing radial Hessian defect on every fixed inner ball of the original pinched sequence. -/

noncomputable section

open Manifold Filter Set MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Connection Geometry.Operator Geometry.Curvature Tensor0SBundle
  Integral.Measure Integral.L2 Analysis
  Analysis.Parabolic.TensorSpectral

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- The smooth radial potentials from the original pinched Bishop ratios have invariant Hessian
converging in average L² to twice the metric on the half-ball, and the scalar calibration
error vanishes after scaling. The height and gradient comparisons hold on the full ball. -/
theorem exists_radial_potentials_tendsto_hessian_of_pinching (hn : 2 ≤ n)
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
    let T := fun i => riemannianBallOf (g i) (x i) (r i / 2)
    let Q := fun i (b : M i → ℝ) (y : M i) => normSq0S (g i) y 2
      (hessTensorAt (g i) b y - (2 : ℝ) • metricTensor0S (g i) y)
    ∃ b : ∀ i, M i → ℝ, (∀ᶠ i in atTop, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (b i) (U i) ∧
      (∀ y ∈ U i, laplacian (LeviCivita (g i)) (g i) (b i) y = c i ∧
        |b i y| ≤ (4 + K i) * (r i) ^ 2) ∧
      IntegrableOn (fun y => (b i y - d₂ i y) ^ 2) (U i) (μ i) ∧
      IntegrableOn (F i (b i)) (U i) (μ i) ∧ IntegrableOn (Q i (b i)) (T i) (μ i)) ∧
      Tendsto (fun i => (∫ y in U i, (b i y - d₂ i y) ^ 2 ∂μ i) /
        ((r i) ^ 4 * (μ i).real (U i))) atTop (𝓝 0) ∧
      Tendsto (fun i => (∫ y in U i, F i (b i) y ∂μ i) /
        ((r i) ^ 2 * (μ i).real (U i))) atTop (𝓝 0) ∧
      Tendsto (fun i => (∫ y in U i, |normGradSqFun (g i) (b i) y - 4 * b i y| ∂μ i) /
        ((r i) ^ 2 * (μ i).real (U i))) atTop (𝓝 0) ∧
      Tendsto (fun i => (∫ y in T i, Q i (b i) y ∂μ i) / (μ i).real (T i)) atTop (𝓝 0) := by
  intro r c K U μ d₂ F T Q
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (show n ≠ 0 by omega)⟩
  obtain ⟨b, hb, hval, hgrad⟩ := exists_radial_poisson_potentials_of_pinching M hn g hg hRic x ht
    htlim hL hδlim hpin hR
  let V := fun i => (μ i).real (U i)
  let v := fun i => (μ i).real (T i)
  let m : ℝ := ((n - 1 : ℕ) : ℝ)
  let C := localRicciCutoffBound n
  let Z := fun i => (∫ y in U i, (b i y - d₂ i y) ^ 2 ∂μ i) / (r i ^ 4 * V i)
  let W := fun i => (∫ y in U i, F i (b i) y ∂μ i) / (r i ^ 2 * V i)
  let τ := fun i => Real.sqrt (max (Z i) (W i))
  let H := fun i (y : M i) => |normGradSqFun (g i) (b i) y - 4 * b i y|
  let B := fun i => (∫ y in U i, H i y ∂μ i) / (r i ^ 2 * V i)
  have hr (i : ℕ) : 0 < r i := mul_pos (ht i) hR
  have hV (i : ℕ) : 0 < V i := riemannianBall_volume_real_pos _ (hg i) _ (hr i)
  have hv (i : ℕ) : 0 < v i := riemannianBall_volume_real_pos _ (hg i) _ (half_pos (hr i))
  have hz (i : ℕ) : 0 ≤ Z i := div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  change Tendsto Z atTop (𝓝 0) at hval
  change Tendsto W atTop (𝓝 0) at hgrad
  have hτ : Tendsto τ atTop (𝓝 0) := by
    simpa only [τ, max_self, Real.sqrt_zero] using (hval.max hgrad).sqrt
  have hτsq (i : ℕ) : τ i ^ 2 = max (Z i) (W i) := Real.sq_sqrt ((hz i).trans (le_max_left _ _))
  have hcal : ∀ᶠ i in atTop, IntegrableOn (H i) (U i) (μ i) ∧ B i ≤ τ i ^ 2 + 8 * τ i := by
    filter_upwards [hb] with i hi
    have hwle := (le_max_right (Z i) (W i)).trans_eq (hτsq i).symm
    have hzle := (le_max_left (Z i) (W i)).trans_eq (hτsq i).symm
    have hh := squared_distance_calibration_le (g i) (hg i) (x i) (hr i) (τ := τ i)
      (Real.sqrt_nonneg _)
      (b i) hi.1 hi.2.2.2 hi.2.2.1
    have hh' := hh (by
      have h := (div_le_iff₀ (mul_pos (sq_pos_of_pos (hr i)) (hV i))).mp hwle
      dsimp only [τ]
      convert h using 1
      ring)
      (by
        have h := (div_le_iff₀ (mul_pos (pow_pos (hr i) 4) (hV i))).mp hzle
        dsimp only [τ]
        convert h using 1
        ring)
    refine ⟨hh'.1, (div_le_iff₀ (mul_pos (sq_pos_of_pos (hr i)) (hV i))).mpr ?_⟩
    exact hh'.2.trans_eq (mul_assoc _ _ _)
  have hB : Tendsto B atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg
      (integral_nonneg fun _ => abs_nonneg _) (by positivity)) (hcal.mono fun i hi => hi.2) ?_
    simpa using (hτ.pow 2).add (hτ.const_mul 8)
  have hrlim : Tendsto r atTop (𝓝 0) := by simpa [r] using htlim.mul_const R
  have hc := (((hrlim.const_mul 2).const_mul (2 * m)).const_add (2 * (n : ℝ)))
  have hK : Tendsto K atTop (𝓝 (4 + 2 * (2 * (n : ℝ)) * (1 + 16 / annularCutoffForcing n))) := by
    simpa only [mul_zero, add_zero, c, K, m] using
      (((hc.const_mul 2).mul_const (1 + 16 / annularCutoffForcing n)).const_add 4)
  have hratio := tendsto_ball_volume_ratio_of_pinched_window M (by omega) g hg hRic x ht htlim hL
    hδlim hpin (half_pos hR) hR
  have hratio' : Tendsto (fun i => V i / v i) atTop (𝓝 ((R / (R / 2)) ^ n)) := by
    simpa only [V, v, T, U, r, mul_div_assoc] using hratio
  let bound := fun i => ((2 * C + m * r i ^ 2) * B i + 4 * m * (4 + K i) * r i ^ 2) *
    (V i / v i)
  have hbd : Tendsto bound atTop (𝓝 0) := by
    have hs := hrlim.pow 2
    have hlim := (((((hs.const_mul m).const_add (2 * C)).mul hB)).add
      (((hK.const_add 4).const_mul (4 * m)).mul hs)).mul hratio'
    simpa only [bound, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_mul] using hlim
  have hall : ∀ᶠ i in atTop, IntegrableOn (Q i (b i)) (T i) (μ i) ∧
      (∫ y in T i, Q i (b i) y ∂μ i) / v i ≤ bound i := by
    filter_upwards [hcal, hb, hrlim.eventually (gt_mem_nhds zero_lt_one)] with i hcal hi hs
    have hc' : 2 * (n : ℝ) ≤ c i := le_add_of_nonneg_right (by positivity [hr i])
    have hK' : 0 ≤ 4 + K i := by
      dsimp only [K, c]
      positivity [(annular_cutoff_forcing_gap_properties n).1, hr i]
    have hh := radial_poisson_half_ball_hessian_le (g i) (hg i)
      (by simpa only [finrank_euclideanSpace_fin] using hn) (x i) (hr i) hs.le
      (by simpa only [finrank_euclideanSpace_fin] using hRic i)
      (by simpa only [finrank_euclideanSpace_fin] using hc') hK' hi.1 hi.2.1 hcal.1
    refine ⟨hh.1, (div_le_div_of_nonneg_right hh.2 (hv i).le).trans_eq ?_⟩
    simp only [finrank_euclideanSpace_fin]
    change ((2 * C / r i ^ 2 + m) * (∫ y in U i, H i y ∂μ i) +
      4 * m * (4 + K i) * r i ^ 2 * V i) / v i = bound i
    dsimp only [bound, B]
    field_simp [(hr i).ne', (hv i).ne', (hV i).ne']
  refine ⟨b, ?_, hval, hgrad, hB, ?_⟩
  · filter_upwards [hb, hall] with i hi hq
    exact ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2, hq.1⟩
  · exact squeeze_zero' (Eventually.of_forall fun i => div_nonneg
      (integral_nonneg fun y => normSq0S_nonneg _ _ _ _) (hv i).le) (hall.mono fun i h => h.2) hbd

end DifferentialGeometry
