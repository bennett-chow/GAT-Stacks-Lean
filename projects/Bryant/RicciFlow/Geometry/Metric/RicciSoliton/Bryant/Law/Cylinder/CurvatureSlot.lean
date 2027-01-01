/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorCommutation
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.TensorThirdOrder

/-! # Differentiating the curvature action on a tensor slot

At the center of a normal frame, the covariant derivative of a curvature
operator acting on three parallel test vectors is the vector obtained by
raising the last index of the covariant derivative of the geometric four-tensor.
This gives a bound using precisely the derivative controlled by the end data. -/

noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint

namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M]
local notation "Vec" => Cₛ^∞⟮I₄; Euc 4, (TangentSpace I₄ : M → Type _)⟯

/-- Curvature applied to smooth tangent sections as a smooth tangent section. -/
def curvatureSlot (g : SmoothRiemannianMetric I₄ M) (U V W : Vec) : Vec :=
  ⟨riemannSec (LeviCivita g) U V W,
    riemannSec_contMDiff (LeviCivita g) U.contMDiff V.contMDiff W.contMDiff⟩

theorem curvatureSlot_apply (g : SmoothRiemannianMetric I₄ M) (U V W : Vec) (x : M) :
    curvatureSlot g U V W x = riemannOp (LeviCivita g) x (U x) (V x) (W x) :=
  (riemannOp_apply_smooth (LeviCivita g) U.contMDiff V.contMDiff W.contMDiff).symm

/-- Intrinsic derivative of the curvature slot in a frame parallel to first order. -/
theorem curvatureSlot_derivative_inner (g : SmoothRiemannianMetric I₄ M)
    (U V W : Vec) (x : M) (d z : TangentSpace I₄ x)
    (hu : (LeviCivita g) U x d = 0) (hv : (LeviCivita g) V x d = 0)
    (hw : (LeviCivita g) W x d = 0) :
    g.inner x z ((LeviCivita g) (curvatureSlot g U V W) x d) =
      metricNabla0S g (metricRm04 g) x
        (Fin.cons d (vec4 (I := I₄) (U x) (V x) (W x) z)) := by
  let Z := parallelTestField g x z
  have hz := parallelTestField_spec g x z
  let S : Fin 4 → Vec := ![U,V,W,Z]
  have hS (y : M) : (fun j => S j y) = vec4 (I := I₄) (U y) (V y) (W y) (Z y) := by
    funext j
    fin_cases j <;> rfl
  have hpar (j : Fin 4) : (LeviCivita g) (S j) x d = 0 := by
    fin_cases j
    · exact hu
    · exact hv
    · exact hw
    · exact congrArg (fun L : TangentSpace I₄ x →L[ℝ] TangentSpace I₄ x => L d) hz.2
  have hf : (fun y => metricRm04 g y (fun j => S j y)) =
      fun y => g.inner y (Z y) (curvatureSlot g U V W y) := by
    funext y
    rw [hS, curvatureSlot_apply, metricRm04_apply, ← metricRm04StandardAt_apply,
      metricRm04StandardAt_eq_inner_riemannOp]
  have hd := differential_tensor_component_parallel g (metricRm04 g) S x d hpar
  rw [hf,hS] at hd
  have hmetric := LeviCivita_isMetricCompatible g
    (Z.contMDiff.mdifferentiable (by simp) x)
    ((curvatureSlot g U V W).contMDiff.mdifferentiable (by simp) x) (mem_univ x) d
  change mvfderiv (I := I₄) (fun y => g.inner y (Z y) (curvatureSlot g U V W y)) x d =
    g.inner x ((LeviCivita g) Z x d) _ + g.inner x (Z x) _ at hmetric
  rw [show (LeviCivita g) Z x d = 0 from hpar 3, map_zero] at hmetric
  change _ = 0 + g.inner x (Z x) _ at hmetric
  rw [zero_add] at hmetric
  rw [show Z x = z from hz.1] at hd hmetric
  exact hmetric.symm.trans hd

end BryantLaw
