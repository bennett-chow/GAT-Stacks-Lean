/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeRowJointRegularity
import RicciFlow.Geometry.Metric.CovectorSharp
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner

/-! The actual two-point covector kernel of the constructed Hodge heat
propagator, obtained from its unique smooth directional rows. -/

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

private theorem row_pairing_integrable (x : M) (v : TangentSpace I x)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    Integrable (fun y => inner0S (g s) y 1
      (oneFormHeatSmoothRow g hst hg hflow x v y) (η y))
      (riemannianVolumeMeasure I M (g s)) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M (g s)) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hc := (inner0S_contMDiff (g s) (oneFormHeatSmoothRow g hst hg hflow x v) η).continuous
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The unweighted smooth directional row is linear in the source tangent
vector, without a scalar heat-kernel hypothesis. -/
def oneFormHeatSmoothRowLinear (x : M) :
    TangentSpace I x →ₗ[ℝ] Tensor0SField (I := I) (M := M) ∞ 1 where
  toFun := oneFormHeatSmoothRow g hst hg hflow x
  map_add' v w := by
    symm
    apply oneFormHeatSmoothRow_unique
    intro η
    change (∫ y, inner0S (g s) y 1
      (oneFormHeatSmoothRow g hst hg hflow x v y +
        oneFormHeatSmoothRow g hst hg hflow x w y) (η y)
        ∂riemannianVolumeMeasure I M (g s)) = _
    simp_rw [inner0S_add_left]
    rw [integral_add (row_pairing_integrable g hst hg hflow x v η)
      (row_pairing_integrable g hst hg hflow x w η),
      oneFormHeatSmoothRow_pairing, oneFormHeatSmoothRow_pairing]
    exact (map_add (cotangentToCLM _) v w).symm
  map_smul' c v := by
    symm
    apply oneFormHeatSmoothRow_unique
    intro η
    change (∫ y, inner0S (g s) y 1
      (c • oneFormHeatSmoothRow g hst hg hflow x v y) (η y)
        ∂riemannianVolumeMeasure I M (g s)) = _
    simp_rw [inner0S_smul_left]
    rw [integral_const_mul, oneFormHeatSmoothRow_pairing]
    exact (map_smul (cotangentToCLM _) c v).symm

private def rowAt (x y : M) : TangentSpace I x →ₗ[ℝ] Tensor0SSpace 1 I y where
  toFun v := oneFormHeatSmoothRowLinear g hst hg hflow x v y
  map_add' v w := congrArg (fun A : Tensor0SField (I := I) (M := M) ∞ 1 => A y)
    ((oneFormHeatSmoothRowLinear g hst hg hflow x).map_add v w)
  map_smul' c v := congrArg (fun A : Tensor0SField (I := I) (M := M) ∞ 1 => A y)
    ((oneFormHeatSmoothRowLinear g hst hg hflow x).map_smul c v)

/-- The actual Hodge heat kernel maps an initial covector at y to a
terminal covector at x. Its normalization uses the initial volume. -/
def oneFormHeatKernel (x y : M) : Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 1 I x :=
  LinearMap.toContinuousLinearMap
    (dualToCotangentLinear.comp ((rowAt g hst hg hflow x y).dualMap.comp
      (cotangentFlatLinear (g s) y).flip))

/-- The constructed kernel is exactly the bilinear kernel represented by
the unique smooth directional rows. -/
theorem oneFormHeatKernel_apply (x y : M) (a : Tensor0SSpace 1 I y)
    (v : TangentSpace I x) :
    oneFormHeatKernel g hst hg hflow x y a (fun _ => v) =
      inner0S (g s) y 1 (oneFormHeatSmoothRow g hst hg hflow x v y) a := by
  rw [inner0S_one_eq_cotangent]
  rfl

/-- The initial-volume kernel representation holds against every source
vector and every actual smooth initial covector field. -/
theorem oneFormHeatKernel_representation (x : M)
    (η : Tensor0SField (I := I) (M := M) ∞ 1) (v : TangentSpace I x) :
    (∫ y, oneFormHeatKernel g hst hg hflow x y (η y) (fun _ => v)
      ∂riemannianVolumeMeasure I M (g s)) =
        oneFormHeatMap g hst hg hflow η x (fun _ => v) := by
  simp only [oneFormHeatKernel_apply]
  exact oneFormHeatSmoothRow_pairing g hst hg hflow x v η

/-- Evaluating this actual two-point kernel on smooth initial covector
and source vector fields gives a jointly smooth scalar function. -/
theorem oneFormHeatKernel_joint_pairing_contMDiff
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiff (I.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : M × M => oneFormHeatKernel g hst hg hflow z.1 z.2 (η z.2)
        (fun _ => X z.1)) := by
  have h := oneFormHeatSmoothRow_joint_contMDiff g hst hg hflow X
    (RicciFlow.Geometry.Metric.covectorSharp (g s) η)
  apply h.congr
  intro z
  rw [oneFormHeatKernel_apply, inner0S_one_eq_eval_sharp_right, cotangentToDual_apply]
  rfl

end RicciFlow.Analysis.Heat.Evolving
