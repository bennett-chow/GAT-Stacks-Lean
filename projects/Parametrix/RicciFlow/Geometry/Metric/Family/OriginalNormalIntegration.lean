/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.OriginalNormalDensity

/-! # Full open-ball change of variables in the original normed model -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Exponential
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F}
  {g : ℝ → SmoothRiemannianMetric I M}
  {f : Fin (Module.finrank ℝ F) → ∀ p : ℝ × M, TangentSpace I p.2}
  {U : Set (ℝ × M)} {r : ℝ}

/-- The actual normal map is smooth on the whole open normal ball. -/
theorem OriginalNormalDensityFrame.slice_smooth (h : OriginalNormalDensityFrame b g f U r)
    {p : ℝ × M} (hp : p ∈ U) :
    ContMDiffOn 𝓘(ℝ, F) I ∞ (originalNormalMap b f g p) (Metric.ball 0 r) := by
  have hs : ContMDiff 𝓘(ℝ, F) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
      (fun v : F => (p, v)) := contMDiff_const.prodMk contMDiff_id
  exact h.map_smooth.comp hs.contMDiffOn (fun _ hv => ⟨hp, hv⟩)

/-- The actual Gram density is continuous on the full open normal ball. -/
theorem OriginalNormalDensityFrame.density_continuousOn
    (h : OriginalNormalDensityFrame b g f U r) {p : ℝ × M} (hp : p ∈ U) :
    ContinuousOn (originalNormalDensity b f g p) (Metric.ball 0 r) := by
  have hs : ContMDiff 𝓘(ℝ, F) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
      (fun v : F => (p, v)) := contMDiff_const.prodMk contMDiff_id
  exact (h.density_smooth.comp hs.contMDiffOn (fun _ hv => ⟨hp, hv⟩)).continuousOn

/-- Injectivity is supplied by the actual normal inverse, not a separate hypothesis. -/
theorem OriginalNormalDensityFrame.injOn (h : OriginalNormalDensityFrame b g f U r)
    {p : ℝ × M} (hp : p ∈ U) : InjOn (originalNormalMap b f g p) (Metric.ball 0 r) := by
  obtain ⟨Ψ, hS, _, hΨ⟩ := h.normal_inverse p hp
  have hi := Ψ.injOn
  change InjOn Ψ.toFun Ψ.source at hi
  rwa [hS, hΨ] at hi

/-- Integrability of every real input is equivalent to integrability against
the actual Jacobian-weighted Euclidean measure. There is no target measurability
or continuity assumption on the input. -/
theorem OriginalNormalDensityFrame.integrableOn_iff
    (h : OriginalNormalDensityFrame b g f U r) {p : ℝ × M} (hp : p ∈ U)
    {S : Set F} (hS : MeasurableSet S) (hSr : S ⊆ Metric.ball 0 r) (φ : M → ℝ) :
    IntegrableOn φ (originalNormalMap b f g p '' S)
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)) ↔
    Integrable (fun v => φ (originalNormalMap b f g p v))
      ((volume.restrict S).withDensity
        (fun v => ENNReal.ofReal (originalNormalDensity b f g p v))) := by
  let Y := originalNormalMap b f g p
  let μ := (volume.restrict S).withDensity
    (fun v => ENNReal.ofReal (originalNormalDensity b f g p v))
  have hm : Measure.map Y μ =
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict (Y '' S) :=
    h.map_volume p hp S hS hSr
  have hc := (h.slice_smooth hp).continuousOn.mono hSr
  have hYm : AEMeasurable Y μ := (hc.aemeasurable (μ := volume) hS).mono_ac
    (withDensity_absolutelyContinuous _ _)
  have hμ : μ.restrict S = μ := by
    rw [restrict_withDensity hS]
    simp only [Measure.restrict_restrict hS, inter_self, μ]
  change Integrable φ ((riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict (Y '' S)) ↔ _
  rw [← hm]
  exact integrable_map_iff_of_restricted_embedding hS hμ hYm
    (ContinuousOn.measurableEmbedding hS hc ((h.injOn hp).mono hSr)) φ

/-- The exact nonnegative formula permits infinite integrals on every
measurable subset, including the entire open normal ball. -/
theorem OriginalNormalDensityFrame.lintegral
    (h : OriginalNormalDensityFrame b g f U r) {p : ℝ × M} (hp : p ∈ U)
    {S : Set F} (hS : MeasurableSet S) (hSr : S ⊆ Metric.ball 0 r)
    (φ : M → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x in originalNormalMap b f g p '' S, φ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1)) =
    ∫⁻ v in S, ENNReal.ofReal (originalNormalDensity b f g p v) *
      φ (originalNormalMap b f g p v) := by
  let Y := originalNormalMap b f g p
  let D := originalNormalDensity b f g p
  have hm : Measure.map Y ((volume.restrict S).withDensity (fun v => ENNReal.ofReal (D v))) =
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict (Y '' S) :=
    h.map_volume p hp S hS hSr
  have hYm := (((h.slice_smooth hp).continuousOn.mono hSr).aemeasurable
    (μ := volume) hS).mono_ac
      (withDensity_absolutelyContinuous (volume.restrict S) (fun v => ENNReal.ofReal (D v)))
  have hDm := ((h.density_continuousOn hp).mono hSr).aemeasurable
    (μ := volume) hS |>.ennreal_ofReal
  rw [← hm, lintegral_map' hφ.aemeasurable hYm]
  exact lintegral_withDensity_eq_lintegral_mul₀' hDm
    (hφ.aemeasurable.comp_aemeasurable hYm)

/-- The signed formula supplies genuine transformed integrability for every
integrable input, without compact support or additional smoothness. -/
theorem OriginalNormalDensityFrame.setIntegral
    (h : OriginalNormalDensityFrame b g f U r) {p : ℝ × M} (hp : p ∈ U)
    {S : Set F} (hS : MeasurableSet S) (hSr : S ⊆ Metric.ball 0 r)
    (φ : M → ℝ) (hφ : IntegrableOn φ (originalNormalMap b f g p '' S)
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) :
    IntegrableOn (fun v => originalNormalDensity b f g p v * φ (originalNormalMap b f g p v)) S ∧
    (∫ x in originalNormalMap b f g p '' S, φ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1)) =
    ∫ v in S, originalNormalDensity b f g p v * φ (originalNormalMap b f g p v) := by
  let Y := originalNormalMap b f g p
  let D := originalNormalDensity b f g p
  have hm : Measure.map Y ((volume.restrict S).withDensity (fun v => ENNReal.ofReal (D v))) =
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict (Y '' S) :=
    h.map_volume p hp S hS hSr
  have hYm := (((h.slice_smooth hp).continuousOn.mono hSr).aemeasurable
    (μ := volume) hS).mono_ac
      (withDensity_absolutelyContinuous (volume.restrict S) (fun v => ENNReal.ofReal (D v)))
  have hDm := ((h.density_continuousOn hp).mono hSr).aemeasurable
    (μ := volume) hS |>.ennreal_ofReal
  have hpos (v : F) : 0 ≤ originalNormalDensity b f g p v := Real.sqrt_nonneg _
  have hcomp := (h.integrableOn_iff hp hS hSr φ).mp hφ
  have hprod := (integrable_withDensity_iff_integrable_smul₀' hDm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hcomp
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, ENNReal.toReal_ofReal (hpos _), smul_eq_mul] using hprod
  · change Integrable φ ((riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict
      (Y '' S)) at hφ
    rw [← hm] at hφ ⊢
    rw [integral_map hYm hφ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hDm
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]

/-- The original full Riemannian-ball integrability equivalence. -/
theorem OriginalNormalDensityFrame.integrableOn_ball_iff
    (h : OriginalNormalDensityFrame b g f U r) {p : ℝ × M} (hp : p ∈ U) (φ : M → ℝ) :
    IntegrableOn φ (riemannianBallOf (g p.1) p.2 r)
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)) ↔
    Integrable (fun v => φ (originalNormalMap b f g p v))
      ((volume.restrict (Metric.ball 0 r)).withDensity
        (fun v => ENNReal.ofReal (originalNormalDensity b f g p v))) := by
  rw [← h.image_ball p hp]
  exact h.integrableOn_iff hp measurableSet_ball Subset.rfl φ

/-- The original nonnegative full-ball change of variables. -/
theorem OriginalNormalDensityFrame.lintegral_ball
    (h : OriginalNormalDensityFrame b g f U r) {p : ℝ × M} (hp : p ∈ U)
    (φ : M → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ x in riemannianBallOf (g p.1) p.2 r, φ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1)) =
    ∫⁻ v in Metric.ball 0 r, ENNReal.ofReal (originalNormalDensity b f g p v) *
      φ (originalNormalMap b f g p v) := by
  rw [← h.image_ball p hp]
  exact h.lintegral hp measurableSet_ball Subset.rfl φ hφ

/-- The original signed full-ball formula and transformed integrability. -/
theorem OriginalNormalDensityFrame.setIntegral_ball
    (h : OriginalNormalDensityFrame b g f U r) {p : ℝ × M} (hp : p ∈ U)
    (φ : M → ℝ) (hφ : IntegrableOn φ (riemannianBallOf (g p.1) p.2 r)
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) :
    IntegrableOn (fun v => originalNormalDensity b f g p v *
      φ (originalNormalMap b f g p v)) (Metric.ball 0 r) ∧
    (∫ x in riemannianBallOf (g p.1) p.2 r, φ x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1)) =
    ∫ v in Metric.ball 0 r, originalNormalDensity b f g p v *
      φ (originalNormalMap b f g p v) := by
  rw [← h.image_ball p hp] at hφ ⊢
  exact h.setIntegral hp measurableSet_ball Subset.rfl φ hφ

end RicciFlow.Geometry.Metric.Family
