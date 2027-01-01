import Continuation.SignatureNormalGramJets.All
import Continuation.SignatureTensorMetrics.All

/-! The original trace-defined Ricci endomorphism and bilinear tensor. -/
noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection

private local instance modelEndomorphismNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance modelEndomorphismNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

private local instance modelBilinearEndomorphismNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance modelBilinearEndomorphismNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

private local instance modelTrilinearEndomorphismNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance modelTrilinearEndomorphismNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace

def ricciEndo (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x where
  toFun Z := riemannOp (LeviCivita (I := I) g) x Z v w
  map_add' Z Z' := by
    have h := (riemannOp (LeviCivita (I := I) g) x).map_add Z Z'
    have happ := congrArg
      (fun (φ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) =>
        φ v w) h
    simp [add_apply]
  map_smul' c Z := by
    have h := (riemannOp (LeviCivita (I := I) g) x).map_smul c Z
    have happ := congrArg
      (fun (φ : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) =>
        φ v w) h
    simp [smul_apply]

@[simp] lemma ricciEndo_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w Z : TangentSpace I x) :
    ricciEndo (I := I) g x v w Z = riemannOp (LeviCivita (I := I) g) x Z v w := rfl

def ricciTensorBilin (g : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun v w => LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v w))
    (fun v v' w => by
      classical
      have hadd : ricciEndo (I := I) g x (v + v') w =
          ricciEndo (I := I) g x v w + ricciEndo (I := I) g x v' w := by
        apply LinearMap.ext
        intro Z
        change riemannOp (LeviCivita (I := I) g) x Z (v + v') w =
          riemannOp (LeviCivita (I := I) g) x Z v w +
            riemannOp (LeviCivita (I := I) g) x Z v' w
        rw [(riemannOp (LeviCivita (I := I) g) x Z).map_add v v']
        rfl
      change LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x (v + v') w) =
        LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v w) +
          LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v' w)
      rw [hadd, map_add])
    (fun c v w => by
      classical
      have hsmul : ricciEndo (I := I) g x (c • v) w = c • ricciEndo (I := I) g x v w := by
        apply LinearMap.ext
        intro Z
        change riemannOp (LeviCivita (I := I) g) x Z (c • v) w =
          c • riemannOp (LeviCivita (I := I) g) x Z v w
        rw [(riemannOp (LeviCivita (I := I) g) x Z).map_smul c v]
        rfl
      change LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x (c • v) w) =
        c • LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v w)
      rw [hsmul, map_smul, smul_eq_mul])
    (fun v w w' => by
      classical
      have hadd : ricciEndo (I := I) g x v (w + w') =
          ricciEndo (I := I) g x v w + ricciEndo (I := I) g x v w' := by
        apply LinearMap.ext
        intro Z
        change riemannOp (LeviCivita (I := I) g) x Z v (w + w') =
          riemannOp (LeviCivita (I := I) g) x Z v w +
            riemannOp (LeviCivita (I := I) g) x Z v w'
        exact ((riemannOp (LeviCivita (I := I) g) x Z v).map_add w w')
      change LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v (w + w')) =
        LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v w) +
          LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v w')
      rw [hadd, map_add])
    (fun c v w => by
      classical
      have hsmul : ricciEndo (I := I) g x v (c • w) = c • ricciEndo (I := I) g x v w := by
        apply LinearMap.ext
        intro Z
        change riemannOp (LeviCivita (I := I) g) x Z v (c • w) =
          c • riemannOp (LeviCivita (I := I) g) x Z v w
        exact ((riemannOp (LeviCivita (I := I) g) x Z v).map_smul c w)
      change LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v (c • w)) =
        c • LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v w)
      rw [hsmul, map_smul, smul_eq_mul])

@[simp] lemma ricciTensorBilin_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    ricciTensorBilin (I := I) g x v w =
      LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v w) :=
  rfl

private def ricciTensorAuxClm (g : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) :=
  haveI : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  let _ : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  { toFun := fun v => LinearMap.toContinuousLinearMap (ricciTensorBilin (I := I) g x v)
    map_add' := fun v v' => by
      ext w
      have := (ricciTensorBilin (I := I) g x).map_add v v'
      have happ := congrArg
        (fun (φ : TangentSpace I x →ₗ[ℝ] ℝ) => φ w) this
      simp [add_apply,
             LinearMap.coe_toContinuousLinearMap']
    map_smul' := fun c v => by
      ext w
      have := (ricciTensorBilin (I := I) g x).map_smul c v
      have happ := congrArg
        (fun (φ : TangentSpace I x →ₗ[ℝ] ℝ) => φ w) this
      simp [smul_apply,
             LinearMap.coe_toContinuousLinearMap', smul_eq_mul]}

@[simp] private lemma ricciTensorAuxClm_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    ricciTensorAuxClm (I := I) g x v w = ricciTensorBilin (I := I) g x v w := rfl

noncomputable def ricciTensor (g : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap (ricciTensorAuxClm (I := I) g x)

theorem ricciTensor_apply (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    ricciTensor (I := I) g x v w =
      LinearMap.trace ℝ (TangentSpace I x) (ricciEndo (I := I) g x v w) := by
  change ricciTensorAuxClm (I := I) g x v w = _
  rw [ricciTensorAuxClm_apply, ricciTensorBilin_apply]


end Curvature
end Geometry
end DifferentialGeometry
