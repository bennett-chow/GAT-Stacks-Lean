/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.RiemannianSpacetime

/-!
# Integration against the actual changing Riemannian volumes

The actual spacetime measure has the original changing slice volumes.
Tonelli and Bochner integration identities use that measure and retain the
original closed interval, even if a larger carrier is subsequently selected.
-/

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff ENNReal NNReal
open DifferentialGeometry
namespace DifferentialGeometry.Integral.Measure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

private local instance (g : SmoothRiemannianMetric I M) :
    SigmaFinite (riemannianVolumeMeasure (I := I) (M := M) g) :=
  riemannianVolumeMeasure_sigmaFinite g

/-- The genuine weighted spacetime measure for the original changing slice volumes. -/
def riemannianSpacetimeMeasure (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) : MeasureTheory.Measure (ℝ × M) :=
  spacetimeMeasure (riemannianVolumeMeasure (I := I) (M := M) q) a b
    (riemannianSpacetimeDensity q g a b)

/-- Compact coefficient regularity proves actual finiteness of the spacetime measure. -/
theorem riemannianSpacetimeMeasure_isFiniteMeasure [CompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J) : IsFiniteMeasure (riemannianSpacetimeMeasure q g a b) := by
  obtain ⟨V, _, hV⟩ := exists_riemannianSpacetimeDensity_mass_bound q g hJ hg hKJ
  exact spacetimeMeasure_isFiniteMeasure _ a b V _
    (measurable_riemannianSpacetimeDensity q g hJ hg hKJ) hV

/-- The nonnegative integral is the actual iterated integral against changing
Riemannian slice volumes. No finiteness premise is imposed on the integrand. -/
theorem lintegral_riemannianSpacetimeMeasure
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J)
    (F : ℝ × M → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂riemannianSpacetimeMeasure q g a b) =
      ∫⁻ r in Icc a b, ∫⁻ x, F (r, x) ∂riemannianVolumeMeasure (I := I) (M := M) (g r) := by
  let ρ := riemannianSpacetimeDensity q g a b
  have hρ := (measurable_riemannianSpacetimeDensity q g hJ hg hKJ).coe_nnreal_ennreal
  rw [riemannianSpacetimeMeasure, spacetimeMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hρ hF]
  rw [MeasureTheory.lintegral_prod _ (hρ.mul hF).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [riemannianVolumeMeasure_eq_spacetimeDensity q g hr]
  have hρr : Measurable (fun x : M => (ρ (r, x) : ℝ≥0∞)) :=
    hρ.comp (measurable_const.prodMk measurable_id)
  have hFr : Measurable (fun x : M => F (r, x)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_withDensity_eq_lintegral_mul _ hρr hFr).symm

/-- A genuinely integrable function integrates against the actual changing
slice volumes. The required weighted product integrability is derived. -/
theorem integral_riemannianSpacetimeMeasure
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ × M → F) (hf : Integrable f (riemannianSpacetimeMeasure q g a b)) :
    (∫ p, f p ∂riemannianSpacetimeMeasure q g a b) =
      ∫ r in Icc a b, ∫ x, f (r, x) ∂riemannianVolumeMeasure (I := I) (M := M) (g r) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  let ρ := riemannianSpacetimeDensity q g a b
  have hρ := (measurable_riemannianSpacetimeDensity q g hJ hg hKJ).coe_nnreal_ennreal
  have hp : Integrable (fun p => (ρ p : ℝ) • f p) ((volume.restrict (Icc a b)).prod μ) := by
    simpa only [riemannianSpacetimeMeasure, spacetimeMeasure, ENNReal.coe_toReal] using
      (integrable_withDensity_iff_integrable_smul' hρ
        (Eventually.of_forall (fun _ => ENNReal.coe_lt_top))).mp hf
  rw [riemannianSpacetimeMeasure, spacetimeMeasure,
    integral_withDensity_eq_integral_toReal_smul hρ
      (Eventually.of_forall (fun _ => ENNReal.coe_lt_top))]
  simp only [ENNReal.coe_toReal]
  rw [integral_prod _ hp]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  rw [integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul q (g r)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x =>
    congrArg (fun v : ℝ => v • f (r, x)) (riemannianSpacetimeDensity_eq q g hr x))

/-- The actual spacetime measure is independent of the reference metric used
only to express its density. -/
theorem riemannianSpacetimeMeasure_reference_independent
    (q q' : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hKJ : Icc a b ⊆ J)
    : riemannianSpacetimeMeasure q g a b = riemannianSpacetimeMeasure q' g a b := by
  apply Measure.ext
  intro S hS
  have hF : Measurable (S.indicator (fun _ : ℝ × M => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hS
  have h := (lintegral_riemannianSpacetimeMeasure q g hJ hg hKJ _ hF).trans
    (lintegral_riemannianSpacetimeMeasure q' g hJ hg hKJ _ hF).symm
  simpa only [lintegral_indicator hS, lintegral_one, Measure.restrict_apply_univ] using h

end DifferentialGeometry.Integral.Measure
