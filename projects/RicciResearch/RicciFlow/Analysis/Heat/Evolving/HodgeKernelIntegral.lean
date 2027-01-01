/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeKernel
import RicciFlow.Geometry.Metric.CovectorExpansion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The constructed two-point kernel has a genuine Bochner integral in
the terminal cotangent fiber and represents the entire propagated form. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (x : M) : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
  tensor0SSpaceNormedAddCommGroup 1 x
private local instance (x : M) : NormedSpace ℝ (Tensor0SSpace 1 I x) :=
  tensor0SSpaceNormedSpace 1 x

private local instance (x : M) : TopologicalSpace (Tensor0SSpace 1 I x) :=
  (tensor0SSpaceNormedAddCommGroup 1 x).toUniformSpace.toTopologicalSpace

/-- For a fixed terminal point and smooth initial datum, the kernel
integrand is smooth with values in the fixed terminal cotangent fiber. -/
theorem oneFormHeatKernel_integrand_contMDiff (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiff I 𝓘(ℝ, Tensor0SSpace 1 I x) ∞
      (fun y => oneFormHeatKernel g hst hg hflow x y (η y)) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  have he (y : M) := RicciFlow.Geometry.Metric.cotangent_eq_sum_dualBasis b
    (oneFormHeatKernel g hst hg hflow x y (η y))
  have hfun := funext he
  rw [hfun]
  apply ContMDiff.sum
  intro i _
  have hc := inner0S_contMDiff (g s) (oneFormHeatSmoothRow g hst hg hflow x (b i)) η
  let L : ℝ →L[ℝ] Tensor0SSpace 1 I x :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (dualToCotangent (b.dualBasis i))
  apply (L.contDiff.contMDiff.comp hc).congr
  intro y
  rw [oneFormHeatKernel_apply]
  rfl

/-- The vector-valued kernel integral is well-defined in the actual
terminal cotangent fiber, with the initial Riemannian volume. -/
theorem oneFormHeatKernel_integrand_integrable (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    Integrable (fun y => oneFormHeatKernel g hst hg hflow x y (η y))
      (riemannianVolumeMeasure I M (g s)) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M (g s)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hc := (oneFormHeatKernel_integrand_contMDiff g hst hg hflow x η).continuous
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The actual one-form propagator is the Bochner integral of the
constructed two-point covector kernel against the original initial volume. -/
theorem oneFormHeatKernel_integral (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    (∫ y, oneFormHeatKernel g hst hg hflow x y (η y)
      ∂riemannianVolumeMeasure I M (g s)) = oneFormHeatMap g hst hg hflow η x := by
  apply cotangentToDualLinear_injective
  apply LinearMap.ext
  intro v
  change (∫ y, oneFormHeatKernel g hst hg hflow x y (η y)
    ∂riemannianVolumeMeasure I M (g s)) (fun _ => v) = _
  let ev : Tensor0SSpace 1 I x →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun α => α (fun _ => v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi := ev.integral_comp_comm (oneFormHeatKernel_integrand_integrable g hst hg hflow x η)
  exact hi.symm.trans (oneFormHeatKernel_representation g hst hg hflow x η v)

end RicciFlow.Analysis.Heat.Evolving
