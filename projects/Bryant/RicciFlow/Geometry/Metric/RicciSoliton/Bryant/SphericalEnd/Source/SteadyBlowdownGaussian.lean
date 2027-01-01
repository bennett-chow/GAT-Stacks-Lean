/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyGaussianIncrement

/-! # Gaussian convergence along arbitrary blow-down scales and moving poles -/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler Topology
open scoped ENNReal NNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.SphericalEnd

/-- A logarithmic curvature error is uniformly linear in the blow-down length scale
on every bounded interval of rescaled elapsed times. -/
theorem gaussian_error_le_linear {l τ R E A : ℝ} (hl : 0 ≤ l) (hτ : 0 ≤ τ)
    (hR : 0 ≤ R) (hRE : R ≤ E) (hA : l ^ 2 * τ ≤ A) (θ : ℝ) :
    2*(θ*l)^2*Real.log (1+τ/2*R) ≤ (4*θ^2*Real.sqrt (A*E/2))*l := by
  let s := τ/2*R
  have hs : 0 ≤ s := mul_nonneg (by positivity) hR
  have hlog : Real.log (1+s) ≤ 2*Real.sqrt s := by
    have h₁ : 1+s ≤ (1+Real.sqrt s)^2 := by nlinarith [Real.sq_sqrt hs,Real.sqrt_nonneg s]
    have hh := Real.log_le_log (by linarith : 0 < 1+s) h₁
    rw [Real.log_pow] at hh
    have h₂ := Real.log_le_sub_one_of_pos (show 0 < 1+Real.sqrt s by positivity)
    norm_num at hh
    linarith
  have hE := hR.trans hRE
  have hbound : l*Real.sqrt s ≤ Real.sqrt (A*E/2) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hs]
    dsimp only [s]
    have h1 := mul_le_mul_of_nonneg_left hRE (mul_nonneg (sq_nonneg l) hτ)
    have h2 := mul_le_mul_of_nonneg_right hA hE
    linarith only [h1,h2]
  have h3 := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*(θ*l)^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hbound (show 0 ≤ 4*θ^2*l by positivity)
  change 2*(θ*l)^2*Real.log (1+s) ≤ _
  linarith only [h3,h4]

local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

/-- For arbitrary moving physical poles and time pairs at finite limiting
rescaled separation σ, the characteristic functions converge to those of
a Gaussian of variance 2Eσ. The assertion includes σ=0 and E=0.
No geometric convergence, pole localization, or choice of H-center is required. -/
theorem _root_.BryantBlueprint.SmoothCylindricalModel.tendsto_gaussian_height_increment
    (S : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {E : ℝ} (hE : ∀ x, hamiltonEnergy g f x = E)
    {ι : Type*} {l : Filter ι} {scale : ι → ℝ} (hn : ∀ᶠ i in l, 0 ≤ scale i)
    (hl : Tendsto scale l (𝓝 0)) (t : ι → Iio (0 : ℝ)) (s : ∀ i, Iio (t i : ℝ))
    {σ : ℝ} (hσ : Tendsto (fun i => (scale i) ^ 2 * ((t i : ℝ) - s i)) l (𝓝 σ))
    (q : ι → M) (θ : ℝ) :
    Tendsto (fun i => ∫ y, Complex.exp ((θ * scale i * (f y - f (q i) - E*((t i : ℝ) - s i)) : ℝ) *
      Complex.I) ∂(backwardProbabilityIn e (t i) (q i) (s i) : Measure M)) l
      (𝓝 (Real.exp (-(θ^2)*E*σ) : ℂ)) := by
  let τ := fun i => (t i : ℝ) - s i
  let z := fun i => (∫ y, Complex.exp ((θ * scale i * (f y - f (q i) - E*τ i) : ℝ) * Complex.I)
      ∂(backwardProbabilityIn e (t i) (q i) (s i) : Measure M))
  let c := fun i => (Real.exp (-(θ^2)*E*((scale i)^2*τ i)) : ℂ)
  have hlim : Tendsto c l (𝓝 (Real.exp (-(θ^2)*E*σ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hσ))
  let A := σ + 1
  have hA := hσ.eventually_le_const (show σ < A by dsimp [A]; linarith)
  have hbound : ∀ᶠ i in l, ‖z i - c i‖ ≤ (4*θ^2*Real.sqrt (A*E/2))*scale i := by
    filter_upwards [hn,hA] with i hi hscale
    have h := S.norm_gaussian_height_increment_le he hE (t i) (s i) (q i) (θ*scale i)
    have he' : -(θ*scale i)^2*E*τ i = -(θ^2)*E*((scale i)^2*τ i) := by ring
    change ‖z i - (Real.exp (-(θ*scale i)^2*E*τ i) : ℂ)‖ ≤ _ at h
    rw [he'] at h
    apply h.trans
    apply gaussian_error_le_linear hi (sub_nonneg.mpr (s i).property.le)
      (S.scalar_nonneg _) _ hscale
    rw [← hE (q i)]
    exact le_add_of_nonneg_right (metric_inner_self_nonneg g (q i) _)
  have h0 : Tendsto (fun i => z i - c i) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
    simpa only [mul_zero] using hl.const_mul (4*θ^2*Real.sqrt (A*E/2))
  simpa only [sub_add_cancel,zero_add] using h0.add hlim

end BryantBlueprint.SphericalEnd
