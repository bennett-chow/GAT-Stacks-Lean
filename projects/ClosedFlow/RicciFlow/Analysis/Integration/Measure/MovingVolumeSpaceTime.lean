/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.VolumeDensityFamily
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! # Space-time integration against actual moving Riemannian volume

The canonical intrinsic volume ratio transfers integrals to one fixed
reference volume. Compact-cylinder integrability and Fubini are derived;
no candidate density or independent measure-evolution law is assumed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Joint continuity of the actual Riemannian volume ratio on an open time slab. -/
theorem continuousOn_riemannianVolumeDensity_open
    (g : ℝ → SmoothRiemannianMetric I M) (q : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2) (J ×ˢ univ) := by
  have hq : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, q.inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    q.contMDiff.comp contMDiff_snd
  intro p hp
  exact (contMDiffAt_riemannianVolumeDensity_family
    (fun _ : ℝ × M => q) (fun p : ℝ × M => g p.1) Prod.snd p hq.contMDiffAt
    (hg.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds hp))).continuousAt.continuousWithinAt

/-- Actual moving-volume integrability on a compact time set and arbitrary
spatial restriction, from joint continuity on the enclosing compact cylinder. -/
theorem integrable_movingVolume_spaceTime
    (g : ℝ → SmoothRiemannianMetric I M) (q : SmoothRiemannianMetric I M)
    {C : Set ℝ} (hC : IsCompact C) (Ω : Set M) (f : ℝ → M → ℝ)
    (hJ : ContinuousOn (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2)
      (C ×ˢ univ))
    (hf : ContinuousOn (Function.uncurry f) (C ×ˢ univ)) :
    Integrable (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2 * f p.1 p.2)
      ((volume.restrict C).prod ((riemannianVolumeMeasure I M q).restrict Ω)) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  have hi := (hJ.mul hf).integrableOn_compact (μ := volume.prod (riemannianVolumeMeasure I M q))
    (hC.prod isCompact_univ)
  have hi' := hi.mono_set (Set.prod_mono (Subset.rfl (s := C)) (subset_univ Ω))
  unfold IntegrableOn at hi'
  rwa [← Measure.prod_restrict] at hi'

/-- Actual density conversion on a Borel spatial set. -/
theorem setIntegral_riemannianVolume_eq_reference
    (q h : SmoothRiemannianMetric I M) {Ω : Set M} (hΩ : MeasurableSet Ω) (f : M → ℝ) :
    (∫ y in Ω, f y ∂riemannianVolumeMeasure I M h) =
      ∫ y in Ω, riemannianVolumeDensity q h y * f y ∂riemannianVolumeMeasure I M q := by
  rw [riemannianVolumeMeasure_eq_withDensity q h, restrict_withDensity hΩ,
    integral_withDensity_eq_integral_toReal_smul
      (riemannianVolumeDensity_contMDiff q h).continuous.measurable.ennreal_ofReal (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (riemannianVolumeDensity_pos q h y).le, smul_eq_mul]

/-- Fubini for the actual moving Riemannian volume and Borel spatial restriction. -/
theorem integral_movingVolume_spaceTime
    (g : ℝ → SmoothRiemannianMetric I M) (q : SmoothRiemannianMetric I M)
    (C : Set ℝ) {Ω : Set M} (hΩ : MeasurableSet Ω) (f : ℝ → M → ℝ)
    (hi : Integrable (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2 * f p.1 p.2)
      ((volume.restrict C).prod ((riemannianVolumeMeasure I M q).restrict Ω))) :
    (∫ p : ℝ × M, riemannianVolumeDensity q (g p.1) p.2 * f p.1 p.2
      ∂((volume.restrict C).prod ((riemannianVolumeMeasure I M q).restrict Ω))) =
        ∫ r in C, ∫ y in Ω, f r y ∂riemannianVolumeMeasure I M (g r) := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with r
  exact (setIntegral_riemannianVolume_eq_reference q (g r) hΩ (f r)).symm

/-- The actual iterated moving-volume integral has a genuine L1 time integrand. -/
theorem integrable_movingVolume_time
    (g : ℝ → SmoothRiemannianMetric I M) (q : SmoothRiemannianMetric I M)
    (C : Set ℝ) {Ω : Set M} (hΩ : MeasurableSet Ω) (f : ℝ → M → ℝ)
    (hi : Integrable (fun p : ℝ × M => riemannianVolumeDensity q (g p.1) p.2 * f p.1 p.2)
      ((volume.restrict C).prod ((riemannianVolumeMeasure I M q).restrict Ω))) :
    IntegrableOn (fun r => ∫ y in Ω, f r y ∂riemannianVolumeMeasure I M (g r)) C volume := by
  let := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace q
  apply hi.integral_prod_left.congr
  filter_upwards with r
  exact (setIntegral_riemannianVolume_eq_reference q (g r) hΩ (f r)).symm
end DifferentialGeometry.Integral.Measure
