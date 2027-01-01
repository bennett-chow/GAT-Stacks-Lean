/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.NormalCoordinates

/-!
# Actual normal integration for measurable supported inputs

The genuine normal Jacobian and actual volume ratio integrate signed measurable
inputs. Continuity of the input is not imposed; its actual integrability is
retained explicitly, allowing the original bounded measurable moving weights.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold BigOperators InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Exact normal integration of an integrable signed input with support in the
actual compact normal image. The density and volume ratio are canonical. -/
theorem actual_normal_integral_of_integrable
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) (s : ℝ)
    {r : ℝ} {K : Set E} (hK : IsCompact K) (hKr : K ⊆ Metric.ball 0 r)
    (hY : ContMDiffOn 𝓘(ℝ, E) I 1
      (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) (Metric.ball 0 r))
    (hinj : InjOn (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) K)
    (f : M → ℝ)
    (hfi : Integrable f (riemannianVolumeMeasure (I := I) (M := M) (g s)))
    (hsupport : ∀ y,
      y ∉ ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' K) → f y = 0) :
    IntegrableOn (fun v => normalCoordinateDensity b e g p v *
      riemannianVolumeDensity (g p.1) (g s)
        (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) *
      f (expMap (g p.1) p.2 (orthonormalFrameVector b e p v))) K volume ∧
    (∫ y, f y ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) =
      ∫ v in K, normalCoordinateDensity b e g p v *
        riemannianVolumeDensity (g p.1) (g s)
          (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) *
        f (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) := by
  let Y : E → M := fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)
  let D := normalCoordinateDensity b e g p
  let R := riemannianVolumeDensity (g p.1) (g s)
  let F : M → ℝ := fun y => R y * f y
  have hDeq : D = fun v =>
      (Measure.addHaarScalarFactor (modelHaar (E := E)) volume : ℝ) *
        paramDensity (g p.1) Y v := by
    funext v
    exact (modelHaarScalarFactor_mul_paramDensity (g p.1) Y v b).symm
  have hD : ContinuousOn D (Metric.ball 0 r) := by
    rw [hDeq]
    exact continuousOn_const.mul (continuousOn_paramDensity (g p.1) Metric.isOpen_ball hY)
  have hYc : ContinuousOn Y K := hY.continuousOn.mono hKr
  have hFi : Integrable F (riemannianVolumeMeasure (I := I) (M := M) (g p.1)) := by
    simpa only [smul_eq_mul] using
      (integrable_riemannianVolumeMeasure_iff (g p.1) (g s) f).mp hfi
  have hFs : ∀ y, y ∉ Y '' K → F y = 0 := by
    intro y hy
    simp only [F, hsupport y hy, mul_zero]
  have hmap : Measure.map Y ((volume.restrict K).withDensity (fun v => ENNReal.ofReal (D v))) =
      (riemannianVolumeMeasure (I := I) (M := M) (g p.1)).restrict (Y '' K) :=
    map_volume_withDensity_orthonormalGram (g p.1) Y b Metric.isOpen_ball
      hK.measurableSet hKr hY hinj
  have hYm := hYc.aemeasurable (μ := volume) hK.measurableSet
  have hYw := hYm.mono_ac (withDensity_absolutelyContinuous
    (volume.restrict K) (fun v => ENNReal.ofReal (D v)))
  have hDm : AEMeasurable (fun v => ENNReal.ofReal (D v)) (volume.restrict K) :=
    ((hD.mono hKr).aemeasurable (μ := volume) hK.measurableSet).ennreal_ofReal
  have hDpos (v : E) : 0 ≤ D v := Real.sqrt_nonneg _
  have hFmap : Integrable F
      (Measure.map Y ((volume.restrict K).withDensity (fun v => ENNReal.ofReal (D v)))) := by
    rw [hmap]
    exact hFi.integrableOn
  have hcomp := (integrable_map_measure hFmap.aestronglyMeasurable hYw).mp hFmap
  have hprod : IntegrableOn (fun v => D v * F (Y v)) K volume := by
    have hh := (integrable_withDensity_iff_integrable_smul₀' hDm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hcomp
    simpa only [IntegrableOn, Function.comp_apply,
      ENNReal.toReal_ofReal (hDpos _), smul_eq_mul] using hh
  refine ⟨?_, ?_⟩
  · simpa only [F, mul_assoc] using hprod
  · calc
      (∫ y, f y ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) =
          ∫ y, F y ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1) := by
        simpa only [smul_eq_mul] using
          integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul (g p.1) (g s) f
      _ = ∫ y in Y '' K, F y ∂riemannianVolumeMeasure (I := I) (M := M) (g p.1) :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hFs).symm
      _ = ∫ y, F y ∂Measure.map Y
          ((volume.restrict K).withDensity (fun v => ENNReal.ofReal (D v))) := by rw [hmap]
      _ = ∫ v, F (Y v) ∂(volume.restrict K).withDensity (fun v => ENNReal.ofReal (D v)) :=
        integral_map hYw hFmap.aestronglyMeasurable
      _ = ∫ v in K, D v * F (Y v) := by
        rw [integral_withDensity_eq_integral_toReal_smul₀ hDm
          (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        simp only [ENNReal.toReal_ofReal (hDpos _), smul_eq_mul]
      _ = _ := by simp only [F, R, Y, D, mul_assoc]

/-- The actual normal-coordinate formula on a compact image for an arbitrary
signed input integrable on that image. No continuity of the input is required. -/
theorem actual_normal_setIntegral
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) (p : ℝ × M) (s : ℝ)
    {r : ℝ} {K : Set E} (hK : IsCompact K) (hKr : K ⊆ Metric.ball 0 r)
    (hY : ContMDiffOn 𝓘(ℝ, E) I 1
      (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) (Metric.ball 0 r))
    (hinj : InjOn (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) K)
    (f : M → ℝ)
    (hfi : IntegrableOn f
      ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' K)
      (riemannianVolumeMeasure (I := I) (M := M) (g s))) :
    IntegrableOn (fun v => normalCoordinateDensity b e g p v *
      riemannianVolumeDensity (g p.1) (g s)
        (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) *
      f (expMap (g p.1) p.2 (orthonormalFrameVector b e p v))) K volume ∧
    (∫ y in ((fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) '' K),
      f y ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) =
      ∫ v in K, normalCoordinateDensity b e g p v *
        riemannianVolumeDensity (g p.1) (g s)
          (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) *
        f (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) := by
  let Y : E → M := fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)
  have him : MeasurableSet (Y '' K) :=
    (hK.image_of_continuousOn (hY.continuousOn.mono hKr)).measurableSet
  have h := actual_normal_integral_of_integrable b e g p s hK hKr hY hinj
    ((Y '' K).indicator f) (hfi.integrable_indicator him) (by
      intro y hy
      exact Set.indicator_of_notMem hy _)
  have he : (fun v => normalCoordinateDensity b e g p v *
      riemannianVolumeDensity (g p.1) (g s) (Y v) *
        (Y '' K).indicator f (Y v)) =ᵐ[volume.restrict K]
      (fun v => normalCoordinateDensity b e g p v *
        riemannianVolumeDensity (g p.1) (g s) (Y v) * f (Y v)) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
    rw [Set.indicator_of_mem (mem_image_of_mem Y hv)]
  refine ⟨h.1.congr he, ?_⟩
  rw [← integral_indicator him]
  exact h.2.trans (integral_congr_ae he)

end DifferentialGeometry.Integral.Measure
