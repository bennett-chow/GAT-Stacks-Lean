/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.TraceDefect
import RicciFlow.CheegerJiangNaber.Sharp.Energies
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! The actual Poisson forcing is controlled by the complete sharp energy. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection Tensor0SBundle
  Geometry.Riemannian.BonnetMyers
open RicciFlow.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual Laplacian defect is bounded by the full corrected sharp energy,
retaining the signed Ricci summand and lower-Ricci gradient correction. -/
theorem laplacianDefect_sq_le_sharpPoissonEnergy (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ Module.finrank ℝ E) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    (laplacian (LeviCivita g) g f x - 2 * (Module.finrank ℝ E : ℝ)) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * sharpPoissonEnergy g (Module.finrank ℝ E) δ f x := by
  have hnR : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hκ : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 := by positivity
  have hH := normSq_le_correctedJetEnergy g hκ
    (by simpa only [neg_mul] using hRic) x
    (hessTensorAt g f x - (2 : ℝ) • metricTensor0S g x) (gradFun g f x)
  change _ ≤ sharpPoissonEnergy g (Module.finrank ℝ E) δ f x at hH
  exact (laplacian_defect_sq_le g hf 2 x).trans
    (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _))

/-- Both sides of the forcing estimate are genuine finite domain integrals
on a relatively compact region. Their integrability is derived from smoothness. -/
theorem integral_laplacianDefect_sq_le_sharpPoissonEnergy
    [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M)
    (hn : 1 ≤ Module.finrank ℝ E) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {Ω : Set M}
    (hΩ : IsCompact (closure Ω)) :
    (∫ x in Ω, (laplacian (LeviCivita g) g f x - 2 * (Module.finrank ℝ E : ℝ)) ^ 2
      ∂Integral.Measure.riemannianVolumeMeasure I M g) ≤
      (Module.finrank ℝ E : ℝ) * ∫ x in Ω, sharpPoissonEnergy g (Module.finrank ℝ E) δ f x
        ∂Integral.Measure.riemannianVolumeMeasure I M g := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let μ := Integral.Measure.riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ :=
    Integral.Measure.riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hFi : IntegrableOn (fun x =>
      (laplacian (LeviCivita g) g f x - 2 * (Module.finrank ℝ E : ℝ)) ^ 2) Ω μ :=
    (((contMDiff_laplacian_leviCivita g hf).continuous.sub continuous_const).pow 2).continuousOn
      |>.integrableOn_compact hΩ |>.mono_set subset_closure
  have hEc := continuous_correctedHessianEnergy g 2
    (((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2) hf
  have hEi : IntegrableOn (sharpPoissonEnergy g (Module.finrank ℝ E) δ f) Ω μ :=
    hEc.continuousOn.integrableOn_compact hΩ |>.mono_set subset_closure
  have hb := integral_mono hFi (hEi.const_mul (Module.finrank ℝ E : ℝ))
    (laplacianDefect_sq_le_sharpPoissonEnergy g hn δ hRic hf)
  simpa only [integral_const_mul] using hb

end CheegerJiangNaber
