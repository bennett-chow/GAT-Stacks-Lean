/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianLevelMoment
import RicciFlow.VolumeDichotomy.ClosedTangentGaussianScaleCoefficients

/-! # Actual column moments after entropy and scale normalization -/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original-reference entropy factors cancel in the actual two-column
moment estimate. Only dimension, scalar deficit, scale ratio, and the normalized
physical localization radius remain in the coefficient. -/
theorem actual_kernel_normalized_level_log_moment_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) {κ p Q Z : ℝ}
    (hκ : 0 ≤ κ) (hp : 0 < p) (hQ : 0 < Q) (hZ : 0 < Z)
    (hscale : (r - s) * p = t - s)
    (hR : ∀ y, -κ / (r - s) ≤ metricScalarAt (S.family.metric s) y)
    (x z y₁ y₂ v₁ v₂ : M) (hz : IsHnCenter S.family.metric K x t r z) (R : ℝ)
    (hd₁ : (riemannianEDistOf (S.family.metric r) z v₁).toReal ≤ R)
    (hd₂ : (riemannianEDistOf (S.family.metric r) z v₂).toReal ≤ R)
    (hlev₁ : K x t y₁ s / 2 ≤ K v₁ r y₁ s)
    (hlev₂ : K x t y₂ s / 2 ≤ K v₂ r y₂ s)
    (hprior : ∀ v u w : M, K v r u s * K v r w s ≤
      Z * Real.exp (-2 * pointedNashEntropy S.family.metric K s r v) *
        (r - s) ^ (-(Module.finrank ℝ E : ℝ)) *
        Real.exp (-(riemannianEDistOf (S.family.metric s) u w).toReal ^ 2 /
          (Q * (r - s)))) :
    let n : ℝ := Module.finrank ℝ E
    let J := Real.sqrt (p * (n / 2 + κ))
    let A := (t - s) ^ n * Real.exp (2 * pointedNashEntropy S.family.metric K s t x) *
      (K x t y₁ s * K x t y₂ s)
    Real.log A +
      ((∫ w, (riemannianEDistOf (S.family.metric s) y₁ w).toReal ^ 2
        ∂conjugateKernelMeasure S.family.metric K r v₁ s) +
      (∫ w, (riemannianEDistOf (S.family.metric s) y₂ w).toReal ^ 2
        ∂conjugateKernelMeasure S.family.metric K r v₂ s)) / (Q * (r - s)) ≤
      2 * Real.log Z + (2 * Real.log 2 + n * Real.log p + n +
        n * Real.log (4 * Real.pi) + 2 * J * Real.sqrt (Hn (Module.finrank ℝ E))) +
      2 * J * (R / Real.sqrt (t - s)) := by
  dsimp only
  let n : ℝ := Module.finrank ℝ E
  let τ := t - s
  let ρ := r - s
  let Nt := pointedNashEntropy S.family.metric K s t x
  have hτ : 0 < τ := sub_pos.mpr (hsr.trans hrt)
  have hρ : 0 < ρ := sub_pos.mpr hsr
  have hnR : 0 ≤ n := by dsimp only [n]; positivity
  have hM := actual_kernel_pair_level_log_moment_bound S hS hK hg hflow hcarrier
    has hsr hrt.le htb hn (-κ / ρ) hR x z y₁ y₂ v₁ v₂ hz hQ hZ
    hd₁ hd₂ hlev₁ hlev₂ hprior
  have hOsc := gaussian_entropy_oscillation_scale_le hτ hρ hp hscale
    (show t-r ≤ τ by dsimp only [τ]; linarith) hnR hκ
    (Hn_pos (Module.finrank ℝ E)).le (R := R)
  have hKa₁ := hK.positive s t has (hsr.trans hrt) htb x y₁
  have hKa₂ := hK.positive s t has (hsr.trans hrt) htb x y₂
  have hlogA : Real.log (τ ^ n * Real.exp (2 * Nt) * (K x t y₁ s * K x t y₂ s)) =
      n * Real.log τ + 2 * Nt + Real.log (K x t y₁ s * K x t y₂ s) := by
    rw [Real.log_mul (mul_ne_zero (Real.rpow_pos_of_pos hτ n).ne' (Real.exp_ne_zero _))
      (mul_ne_zero hKa₁.ne' hKa₂.ne'),
      Real.log_mul (Real.rpow_pos_of_pos hτ n).ne' (Real.exp_ne_zero _),
      Real.log_rpow hτ, Real.log_exp]
  have hlogscale : Real.log τ = Real.log ρ + Real.log p := by
    change Real.log (t - s) = Real.log (r - s) + Real.log p
    rw [← hscale]
    exact Real.log_mul hρ.ne' hp.ne'
  have hlogfour : Real.log (4 * Real.pi * ρ) = Real.log (4 * Real.pi) + Real.log ρ :=
    Real.log_mul (mul_pos (by norm_num) Real.pi_pos).ne' hρ.ne'
  have hnegdiv : -κ / ρ = -(κ / ρ) := neg_div _ _
  rw [show r - s = ρ from rfl, hnegdiv, sub_neg_eq_add, hlogfour] at hM
  change Real.log (τ ^ n * Real.exp (2 * Nt) * (K x t y₁ s * K x t y₂ s)) + _ ≤ _
  rw [hlogA, hlogscale]
  linear_combination hM + 2 * hOsc

end RicciFlow.VolumeDichotomy
