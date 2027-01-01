/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FramePullback
import RicciFlow.Geometry.Hodge.FrameProjectionCoefficients
import RicciFlow.Geometry.Hodge.FrameCoframeReconstruction
import RicciFlow.Geometry.Hodge.FrameSmoothProjectedSolution
import RicciFlow.Geometry.Integration.Isometry

/-! # Actual scalar mean projection commutes with smooth metric isometries

The fields are related by the genuine derivative of the base diffeomorphism.
Volume preservation follows from its actual metric isometry equation. The
proved coefficient-averaging formula then supplies naturality of the genuine
Hilbert projection and its smooth complement in every form degree.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M)
  (X Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hXframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (hXorth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
  (hYorth : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0)
  (Φ : M ≃ₘ⟮I, I⟯ M)
  (hmetric : ∀ x v w,
    g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w)
  (hXY : ∀ i x, mfderiv I I Φ x (X i x) = Y i (Φ x))

include hmetric hXY in
/-- The actual scalar Hilbert mean, represented as a smooth form, commutes
with genuine smooth isometric pullback between derivative-related frames. -/
theorem frameMeanProjection_pullback {k : ℕ} (α : DifferentialForm I M k) :
    frameMeanProjection g X hXframe hXorth k (toFormL2 g k (pullback Φ Φ.contMDiff α)) =
      pullback Φ Φ.contMDiff (frameMeanProjection g Y hYframe hYorth k (toFormL2 g k α)) := by
  have hm := measurePreserving_riemannianVolume_of_metric_isometry g Φ hmetric
  have he (v : Fin k → ι) :
      formCoefficient X
          (frameMeanProjection g X hXframe hXorth k (toFormL2 g k (pullback Φ Φ.contMDiff α))) v =
        formCoefficient X
          (pullback Φ Φ.contMDiff
            (frameMeanProjection g Y hYframe hYorth k (toFormL2 g k α))) v := by
    ext x
    rw [formCoefficient_frameMeanProjection_smooth,
      formCoefficient_pullback X Y Φ Φ.contMDiff hXY,
      formCoefficient_frameMeanProjection_smooth]
    congr 1
    rw [integralSmooth_apply, integralSmooth_apply]
    calc
      _ = ∫ y, formCoefficient Y α v (Φ y) ∂riemannianVolumeMeasure I M g :=
        integral_congr_ae (Filter.Eventually.of_forall fun y =>
          formCoefficient_pullback X Y Φ Φ.contMDiff hXY α v y)
      _ = _ := hm.integral_comp Φ.toHomeomorph.measurableEmbedding _
  calc
    _ = (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
        scalarMultiply
          (formCoefficient X
            (frameMeanProjection g X hXframe hXorth k
              (toFormL2 g k (pullback Φ Φ.contMDiff α))) v)
          (coefficientRepresenter g X k v) :=
      (sum_coefficients_coframe g X hXframe hXorth _).symm
    _ = (k.factorial : ℝ)⁻¹ • ∑ v : Fin k → ι,
        scalarMultiply
          (formCoefficient X
            (pullback Φ Φ.contMDiff
              (frameMeanProjection g Y hYframe hYorth k (toFormL2 g k α))) v)
          (coefficientRepresenter g X k v) := by simp only [he]
    _ = _ := sum_coefficients_coframe g X hXframe hXorth _

include hmetric hXY in
/-- The genuine smooth complementary projection has the same naturality law. -/
theorem frameMeanComplement_pullback {k : ℕ} (α : DifferentialForm I M k) :
    frameMeanComplement g X hXframe hXorth k (pullback Φ Φ.contMDiff α) =
      pullback Φ Φ.contMDiff (frameMeanComplement g Y hYframe hYorth k α) := by
  change pullback Φ Φ.contMDiff α -
    frameMeanProjection g X hXframe hXorth k (toFormL2 g k (pullback Φ Φ.contMDiff α)) =
      pullbackLinearMap Φ Φ.contMDiff k
        (α - frameMeanProjection g Y hYframe hYorth k (toFormL2 g k α))
  rw [map_sub, frameMeanProjection_pullback g X Y hXframe hXorth hYframe hYorth Φ hmetric hXY]
  rfl

end DifferentialGeometry.Geometry.Hodge.Frame
