/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.PositiveDensityTest
import RicciFlow.Analysis.Entropy.LocalW
import RicciFlow.Analysis.Entropy.SlicePerelmanV
import RicciFlow.Analysis.Entropy.CutoffError
import RicciFlow.Pseudolocality.Entropy.LocalizationIdentity

/-! # One initial cutoff bounds the actual local entropy -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Pseudolocality.Entropy
open RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Entropy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same initial cutoff controls the actual entropy by its localized
Perelman density, gradient error and missing mass. No positive cutoff lower
bound or mass normalization is used. -/
private theorem localW_sqrt_density_mul_cutoff_le_explicit (g : SmoothRiemannianMetric I M)
    {u η : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ x, 0 < u x)
    (hui : Integrable u (riemannianVolumeMeasure (I := I) (M := M) g))
    (hum : (∫ x, u x ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ 1)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (η ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport η) (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    {τ G : ℝ} (hτ : 0 ≤ τ) (hG : 0 ≤ G)
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      4 * g.inner x (gradientFun g η x) (gradientFun g η x) ≤ G) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let φ := fun x => -Real.log (u x) - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)
    let v := fun x => (τ * (2 * laplacian (LeviCivita g) g φ x -
      g.inner x (gradientFun g φ x) (gradientFun g φ x) + metricScalarAt g x) +
      φ x - (Module.finrank ℝ E : ℝ)) * u x
    let ψ := fun x => Real.sqrt (u x) * η x
    localW g ψ τ ≤ (∫ x, v x * η x ^ 2 ∂μ) + τ * G + 1 - (∫ x, ψ x ^ 2 ∂μ) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let ψ := fun x => Real.sqrt (u x) * η x
  let φ := fun x => -Real.log (u x) - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * τ)
  let V := fun x => τ * (2 * laplacian (LeviCivita g) g φ x -
    g.inner x (gradientFun g φ x) (gradientFun g φ x) + metricScalarAt g x) +
    φ x - (Module.finrank ℝ E : ℝ)
  let B := fun x => u x * g.inner x (gradientFun g η x) (gradientFun g η x)
  obtain ⟨_, hB, _, _, heq⟩ := integral_localization_identity g hu hu0 hη
    (fun x => (hrange x).1) hc τ
  have hηc := continuous_of_chart_locallyLipschitz hη
  have herr := integral_density_cutoff_entropy_le_missing_mass μ hui
    (Filter.Eventually.of_forall (fun x => (hu0 x).le)) (hηc.pow 2).aemeasurable
    (Filter.Eventually.of_forall (fun x => show η x ^ 2 ∈ Icc (0 : ℝ) 1 from
      ⟨sq_nonneg _, by nlinarith [(hrange x).1, (hrange x).2]⟩))
  have henergy : 4 * (∫ x, B x ∂μ) ≤ G := by
    have hb := integral_mono_ae (hB.const_mul 4) (hui.const_mul G) (by
      filter_upwards [hgrad] with x hx
      nlinarith [mul_le_mul_of_nonneg_left hx (hu0 x).le])
    simp only [integral_const_mul] at hb
    exact hb.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hum hG)
  have hsquare (x : M) : ψ x ^ 2 = u x * η x ^ 2 := by
    dsimp only [ψ]
    rw [mul_pow, Real.sq_sqrt (hu0 x).le]
  have hweq : localW g ψ τ = (∫ x, u x * η x ^ 2 * V x ∂μ) +
      4 * τ * (∫ x, B x ∂μ) + (∫ x, u x * Real.negMulLog (η x ^ 2) ∂μ) := by
    simpa only [localW, localWDensity, Real.negMulLog_eq_neg, sub_eq_add_neg, ψ, B, μ, V, φ]
      using heq
  change localW g ψ τ ≤ (∫ x, V x * u x * η x ^ 2 ∂μ) + τ * G + 1 - (∫ x, ψ x ^ 2 ∂μ)
  rw [hweq]
  have hmass : (∫ x, ψ x ^ 2 ∂μ) = ∫ x, u x * η x ^ 2 ∂μ := integral_congr_ae
    (Filter.Eventually.of_forall hsquare)
  have hentropy := herr.2.2.trans (sub_le_sub_right hum _)
  simp only [Pi.pow_apply] at hentropy
  rw [hmass]
  have hpair : (∫ x, u x * η x ^ 2 * V x ∂μ) = (∫ x, V x * u x * η x ^ 2 ∂μ) := by
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hpair]
  nlinarith only [hentropy, mul_le_mul_of_nonneg_left henergy hτ]

/-- The actual initial cutoff estimate uses the canonical Perelman density.
The same cutoff supplies its pairing, gradient error and missing mass. -/
theorem localW_sqrt_density_mul_cutoff_le (g : SmoothRiemannianMetric I M)
    {u η : M → ℝ} (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ x, 0 < u x)
    (hui : Integrable u (riemannianVolumeMeasure (I := I) (M := M) g))
    (hum : (∫ x, u x ∂riemannianVolumeMeasure (I := I) (M := M) g) ≤ 1)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (η ∘ (extChartAt I α).symm))
    (hc : HasCompactSupport η) (hrange : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    {τ G : ℝ} (hτ : 0 < τ) (hG : 0 ≤ G)
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      4 * g.inner x (gradientFun g η x) (gradientFun g η x) ≤ G) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) g
    let ψ := fun x => Real.sqrt (u x) * η x
    localW g ψ τ ≤ (∫ x, slicePerelmanV g u τ x * η x ^ 2 ∂μ) +
      τ * G + 1 - (∫ x, ψ x ^ 2 ∂μ) := by
  have h := localW_sqrt_density_mul_cutoff_le_explicit g hu hu0 hui hum hη hc hrange hτ.le hG hgrad
  dsimp only at h ⊢
  rwa [slicePerelmanV_eq_explicit g hu0 hτ]

end RicciFlow.Pseudolocality.Entropy
