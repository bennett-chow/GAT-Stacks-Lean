/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianLevelSeparation
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianScaleCoefficients

/-! # Actual localized level estimates with a uniform dimensionless coefficient -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap RicciFlow.Bamler.Variance
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine localized columns and their pair share one dimensionless
coefficient depending only on dimension, scalar deficit and the scale ratio.
The original kernel, probability, entropy reference and physical sets remain. -/
theorem actual_kernel_normalized_localized_level_bounds
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) {κ p : ℝ} (hκ : 0 ≤ κ) (hp : 0 < p)
    (hscale : (r - s) * p = t - s)
    (hR : ∀ y, -κ / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (x y₁ y₂ z : M) (hz : IsHnCenter S.family.metric K x t r z) (R : ℝ) :
    let n : ℝ := Module.finrank ℝ E
    let L := (kernelBound (Module.finrank ℝ E) κ) ^ 2 * p ^ n *
      Real.exp (4 * p * (n / 2 + κ))
    let F := (t - s) ^ n * Real.exp (2 * pointedNashEntropy S.family.metric K s t x)
    let ν := conjugateKernelMeasure S.family.metric K t x r
    let A := fun w => {v | K x t w s / 2 ≤ K v r w s} ∩
      riemannianBallOf (S.family.metric r) z R
    let δ := Real.exp (-(max (R - Real.sqrt (Hn (Module.finrank ℝ E) * (t-r))) 0) ^ 2 /
      (4 * (t-r)))
    (∀ w : M, F * (K x t w s) ^ 2 ≤ 4 * L * (ν.real (A w) + δ)) ∧
      F ^ 2 * (K x t y₁ s * K x t y₂ s) ^ 2 ≤ 16 * L ^ 2 *
        (Real.exp (-(riemannianSetDist (S.family.metric r) (A y₁) (A y₂)) ^ 2 /
          (8 * (t-r))) + 3 * δ) := by
  dsimp only
  let n : ℝ := Module.finrank ℝ E
  let τ := t - s
  let ρ := r - s
  let Nt := pointedNashEntropy S.family.metric K s t x
  let D₀ := kernelBound (Module.finrank ℝ E) κ
  let L := D₀ ^ 2 * p ^ n * Real.exp (4 * p * (n / 2 + κ))
  let F := τ ^ n * Real.exp (2 * Nt)
  let L₀ := (D₀ / ρ ^ (n / 2)) ^ 2 *
    Real.exp (-2 * Nt + 4 * (t-r) * (n / (2 * ρ) + κ / ρ))
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let A := fun w => {v | K x t w s / 2 ≤ K v r w s} ∩
    riemannianBallOf (S.family.metric r) z R
  let δ := Real.exp (-(max (R - Real.sqrt (Hn (Module.finrank ℝ E) * (t-r))) 0) ^ 2 /
    (4 * (t-r)))
  have hτ : 0 < τ := sub_pos.mpr (hsr.trans hrt)
  have hρ : 0 < ρ := sub_pos.mpr hsr
  have hnR : 0 ≤ n := by dsimp only [n]; positivity
  have hcoefficient : F * L₀ ≤ L :=
    gaussian_column_l2_coefficient_scale_le hτ hρ hp hscale (by dsimp only [τ]; linarith)
      hnR hκ
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hcancel : -(-κ / ρ) * ρ = κ := by field_simp [hρ.ne']
  have hmax : max 0 (-(-κ / ρ) * ρ) = κ := by rw [hcancel, max_eq_right hκ]
  change (∀ w : M, F * (K x t w s) ^ 2 ≤ 4 * L * (ν.real (A w) + δ)) ∧
    F ^ 2 * (K x t y₁ s * K x t y₂ s) ^ 2 ≤ 16 * L ^ 2 *
      (Real.exp (-(riemannianSetDist (S.family.metric r) (A y₁) (A y₂)) ^ 2 /
        (8 * (t-r))) + 3 * δ)
  have hnegdiv : -κ / ρ = -(κ / ρ) := neg_div _ _
  constructor
  · intro w
    have hh := actual_kernel_column_localized_superlevel_mass S hS hK hg hflow hcarrier
      has hsr hrt htb hn (-κ / ρ) hR x w z hz R
    dsimp only at hh
    change (K x t w s) ^ 2 ≤ 4 *
      ((kernelBound (Module.finrank ℝ E) (max 0 (-(-κ / ρ) * ρ)) / ρ ^ (n / 2)) ^ 2 *
        Real.exp (-2 * Nt + 4 * (t-r) * (n / (2 * ρ) - (-κ / ρ)))) *
      (ν.real (A w) + δ) at hh
    rw [hmax, hnegdiv, sub_neg_eq_add] at hh
    change (K x t w s) ^ 2 ≤ 4 * L₀ * (ν.real (A w) + δ) at hh
    calc
      _ ≤ F * (4 * L₀ * (ν.real (A w) + δ)) := mul_le_mul_of_nonneg_left hh hF
      _ = 4 * (F * L₀) * (ν.real (A w) + δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcoefficient (by norm_num)) (by positivity)
  · have hh := actual_kernel_pair_le_localized_level_separation S hS hK hg hflow hcarrier
      has hsr hrt htb hn (-κ / ρ) hR x y₁ y₂ z hz R
    dsimp only at hh
    rw [show r - s = ρ from rfl] at hh
    rw [hmax, hnegdiv, sub_neg_eq_add] at hh
    change (K x t y₁ s * K x t y₂ s) ^ 2 ≤ 16 * L₀ ^ 2 *
      (Real.exp (-(riemannianSetDist (S.family.metric r) (A y₁) (A y₂)) ^ 2 /
        (8 * (t-r))) + 3 * δ) at hh
    have hsq := (sq_le_sq₀ (mul_nonneg hF hL₀) hL).mpr hcoefficient
    calc
      _ ≤ F ^ 2 * (16 * L₀ ^ 2 *
          (Real.exp (-(riemannianSetDist (S.family.metric r) (A y₁) (A y₂)) ^ 2 /
            (8 * (t-r))) + 3 * δ)) := mul_le_mul_of_nonneg_left hh (sq_nonneg F)
      _ = 16 * (F * L₀) ^ 2 *
          (Real.exp (-(riemannianSetDist (S.family.metric r) (A y₁) (A y₂)) ^ 2 /
            (8 * (t-r))) + 3 * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)

end RicciFlow.VolumeDichotomy
