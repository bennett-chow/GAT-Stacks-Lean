/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalDensity
import RicciFlow.MeasureTheory.Integral.RestrictedEmbedding

/-! # Full normal-ball integration with the actual Euclidean Jacobian -/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- The actual Gram density is continuous for a C1 actual normal map. -/
theorem normalCoordinateDensity_continuousOn
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) {r : ℝ}
    (hY : ContMDiffOn 𝓘(ℝ, E) I 1
      (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) (Metric.ball 0 r)) :
    ContinuousOn (normalCoordinateDensity b e g p) (Metric.ball 0 r) := by
  have he : normalCoordinateDensity b e g p = fun v =>
      (Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ) *
        paramDensity (g p.1)
          (fun w => expMap (g p.1) p.2 (orthonormalFrameVector b e p w)) v := by
    funext v
    exact (modelHaarScalarFactor_mul_paramDensity (g p.1)
      (fun w => expMap (g p.1) p.2 (orthonormalFrameVector b e p w)) v b).symm
  rw [he]
  exact continuousOn_const.mul (continuousOn_paramDensity (g p.1) Metric.isOpen_ball hY)

/-- Full integrability equivalence for every signed input on any measurable
subset of the actual normal ball. No continuity or target measurability is
added to the input: the genuine injective parametrization supplies the equivalence. -/
theorem actual_normal_integrableOn_iff
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) {r : ℝ}
    (hY : ContMDiffOn 𝓘(ℝ, E) I 1
      (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) (Metric.ball 0 r))
    {S : Set E} (hS : MeasurableSet S) (hSr : S ⊆ Metric.ball 0 r)
    (hinj : InjOn (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) S)
    (f : M → ℝ) :
    IntegrableOn f
      ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' S)
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)) ↔
    Integrable (fun v => f (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))
      ((volume.restrict S).withDensity
        (fun v => ENNReal.ofReal (normalCoordinateDensity b e g p v))) := by
  let Y := fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)
  let μ := (volume.restrict S).withDensity
    (fun v => ENNReal.ofReal (normalCoordinateDensity b e g p v))
  have hm : Measure.map Y μ =
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict (Y '' S) :=
    map_volume_withDensity_orthonormalGram (g p.1) Y b Metric.isOpen_ball hS hSr hY hinj
  have hYm : AEMeasurable Y μ :=
    ((hY.continuousOn.mono hSr).aemeasurable (μ := volume) hS).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hμ : μ.restrict S = μ := by
    rw [restrict_withDensity hS]
    simp only [Measure.restrict_restrict hS, inter_self, μ]
  change Integrable f ((riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict (Y '' S)) ↔ _
  rw [← hm]
  exact integrable_map_iff_of_restricted_embedding hS hμ hYm
    (ContinuousOn.measurableEmbedding hS (hY.continuousOn.mono hSr) hinj) f

/-- Nonnegative measurable inputs have the exact normal change of variables
on the full open ball and on every measurable subset. Infinite integrals are allowed. -/
theorem actual_normal_lintegral
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) {r : ℝ}
    (hY : ContMDiffOn 𝓘(ℝ, E) I 1
      (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) (Metric.ball 0 r))
    {S : Set E} (hS : MeasurableSet S) (hSr : S ⊆ Metric.ball 0 r)
    (hinj : InjOn (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) S)
    (f : M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' S),
      f y ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1)) =
    ∫⁻ v in S, ENNReal.ofReal (normalCoordinateDensity b e g p v) *
      f (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) := by
  let Y := fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)
  let D := normalCoordinateDensity b e g p
  have hm : Measure.map Y ((volume.restrict S).withDensity
      (fun v => ENNReal.ofReal (D v))) =
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict (Y '' S) :=
    map_volume_withDensity_orthonormalGram (g p.1) Y b
      Metric.isOpen_ball hS hSr hY hinj
  have hYm := ((hY.continuousOn.mono hSr).aemeasurable (μ := volume) hS).mono_ac
    (withDensity_absolutelyContinuous (volume.restrict S) (fun v => ENNReal.ofReal (D v)))
  have hDm := ((normalCoordinateDensity_continuousOn b e g p hY).mono hSr).aemeasurable
    (μ := volume) hS |>.ennreal_ofReal
  rw [← hm, lintegral_map' hf.aemeasurable hYm]
  exact lintegral_withDensity_eq_lintegral_mul₀' hDm
    (hf.aemeasurable.comp_aemeasurable hYm)

/-- Every signed integrable input has the exact formula with standard
Euclidean volume and the actual positive Gram density. Its transformed integrand
is genuinely integrable, even without continuity or compact support inside the ball. -/
theorem actual_normal_setIntegral_of_integrableOn
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) {r : ℝ}
    (hY : ContMDiffOn 𝓘(ℝ, E) I 1
      (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) (Metric.ball 0 r))
    {S : Set E} (hS : MeasurableSet S) (hSr : S ⊆ Metric.ball 0 r)
    (hinj : InjOn (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) S)
    (f : M → ℝ) (hf : IntegrableOn f
      ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' S)
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) :
    IntegrableOn (fun v => normalCoordinateDensity b e g p v *
      f (expMap (g p.1) p.2 (orthonormalFrameVector b e p v))) S ∧
    (∫ y in ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' S),
      f y ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1)) =
      ∫ v in S, normalCoordinateDensity b e g p v *
        f (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) := by
  let Y := fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)
  let D := normalCoordinateDensity b e g p
  have hm : Measure.map Y ((volume.restrict S).withDensity
      (fun v => ENNReal.ofReal (D v))) =
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict (Y '' S) :=
    map_volume_withDensity_orthonormalGram (g p.1) Y b
      Metric.isOpen_ball hS hSr hY hinj
  have hYm := ((hY.continuousOn.mono hSr).aemeasurable (μ := volume) hS).mono_ac
    (withDensity_absolutelyContinuous (volume.restrict S) (fun v => ENNReal.ofReal (D v)))
  have hDm := ((normalCoordinateDensity_continuousOn b e g p hY).mono hSr).aemeasurable
    (μ := volume) hS |>.ennreal_ofReal
  have hpos (v : E) : 0 ≤ normalCoordinateDensity b e g p v := Real.sqrt_nonneg _
  have hcomp := (actual_normal_integrableOn_iff b e g p hY hS hSr hinj f).mp hf
  have hprod := (integrable_withDensity_iff_integrable_smul₀' hDm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hcomp
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, ENNReal.toReal_ofReal (hpos _), smul_eq_mul] using hprod
  · change Integrable f ((riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict
      (Y '' S)) at hf
    rw [← hm] at hf ⊢
    rw [integral_map hYm hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hDm
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]

end DifferentialGeometry.Integral.Measure
