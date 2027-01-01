/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CovariantTensor.Product
import RicciFlow.Geometry.Operator.IntrinsicHessian
import RicciFlow.Bundle.PartialMfderiv.Time
import DifferentialGeometry.Geometry.Operator.HessianDivergence
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
/-! # Actual scalar differential and rough Laplacian

The Levi-Civita commutator is evaluated in every tangent direction. For a heat
solution it gives the actual Ricci-corrected covector equation. On a Ricci flow
this correction is the metric-compatible time connection; no metric evolution
for an arbitrary family is asserted here.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
noncomputable section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
namespace RicciFlow.Geometry.Operator
/-- The actual rough Levi-Civita Laplacian of a scalar differential, in every tangent direction. -/
theorem roughLap0SField_du_apply (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) (v : TangentSpace I x) :
    roughLap0SField g (duSec f f.contMDiff) x (fun _ : Fin 1 => v) =
      differential1FormFun (laplacian (LeviCivita g) g f) x (fun _ : Fin 1 => v) +
      metricRicciAt g x (vec2 v (gradientFun g f x)) := by
  simpa only [roughLap0SField_apply, roughLap0STensor_apply, metricNabla0S,
    nablaHessSec, hessianSec, metricCov, LeviCivita] using hessian_divergence g f x v
end RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Operator
/-- The Ricci term in the actual differential commutator is the pullback action
of the metric-raised Ricci endomorphism. -/
theorem roughLap0SField_du_ricciSharp [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (v : TangentSpace I x) :
    roughLap0SField g (duSec f f.contMDiff) x (fun _ : Fin 1 => v) =
      mvfderiv (I := I) (laplacian (LeviCivita g) g f) x v +
      mvfderiv (I := I) f x (ricciSharp g x v) := by
  rw [roughLap0SField_du_apply, differential1FormFun_apply_eq_mvfderiv,
    metricRicciAt_apply_eq_ricciTensor]
  congr 1
  rw [← inner_ricciSharp, g.symm]
  rw [← differential1FormFun_apply_eq_inner_gradientFun,
    differential1FormFun_apply_eq_mvfderiv]

/-- A scalar heat solution has zero Ricci-corrected covector heat operator.
The time regularity is confined to the stated open interval. -/
theorem heat_differential_ricci_corrected [I.Boundaryless]
    {U : Set ℝ} (hU : IsOpen U) {t : ℝ} (ht : t ∈ U)
    (g : SmoothRiemannianMetric I M) {u : ℝ → M → ℝ}
    (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 2
      (fun p : ℝ × M => u p.1 p.2) (U ×ˢ univ))
    (hu : ContMDiff I 𝓘(ℝ) ∞ (u t))
    (hheat : ∀ y, HasDerivAt (fun r => u r y) (laplacian (LeviCivita g) g (u t) y) t)
    (x : M) (v : TangentSpace I x) :
    deriv (fun r => mvfderiv (I := I) (u r) x v) t +
      mvfderiv (I := I) (u t) x (ricciSharp g x v) -
      roughLap0SField g (duSec (u t) hu) x (fun _ : Fin 1 => v) = 0 := by
  have htime : (fun y => deriv (fun r => u r y) t) =
      (fun y => laplacian (LeviCivita g) g (u t) y) := funext fun y => (hheat y).deriv
  have hd := hasDerivAt_mvfderiv_time_of_contMDiffOn hU ht hF
    (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) v
  rw [htime] at hd
  have hc := roughLap0SField_du_ricciSharp g (⟨u t, hu⟩ : C^∞⟮I, M; ℝ⟯) x v
  change roughLap0SField g (duSec (u t) hu) x (fun _ : Fin 1 => v) =
      mvfderiv (I := I) (laplacian (LeviCivita g) g (u t)) x v +
      mvfderiv (I := I) (u t) x (ricciSharp g x v) at hc
  rw [hd.deriv, hc, sub_self]
end RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Operator
/-- Covariant derivative of the actual differential tensor square. -/
theorem metricNabla0S_du_product_apply [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (z v w : TangentSpace I x) :
    metricNabla0S g (tensor0SFieldProduct ∞ (duSec f hf) (duSec f hf)) x
      (Fin.cons z (vec2 v w)) =
      hessFun g f x z v * mvfderiv (I := I) f x w +
      mvfderiv (I := I) f x v * hessFun g f x z w := by
  rw [metricNabla0S_product]
  have he : vec2 v w = Fin.append (fun _ : Fin 1 => v) (fun _ : Fin 1 => w) := by
    ext i; fin_cases i <;> rfl
  rw [he, tensor0SProductNabla_apply]
  have hh (a b : TangentSpace I x) :
      metricNabla0S g (duSec f hf) x (Fin.cons a (fun _ : Fin 1 => b)) =
        hessFun g f x a b := by
    have hv : Fin.cons a (fun _ : Fin 1 => b) = vec2 a b := by
      ext i; fin_cases i <;> rfl
    rw [hv]
    change hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 a b) = _
    rw [hessianSec_eq_hessTensorAt, hessTensorAt_apply]
  rw [hh, hh, duSec_apply f hf x]
  simp only [differential1FormFun_apply_eq_mvfderiv f x]
end RicciFlow.Geometry.Operator
namespace RicciFlow.Geometry.Operator
/-- Full rough Laplacian of the actual differential tensor product. -/
theorem roughLap0SField_du_product_apply [I.Boundaryless] {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M)
    (basis : Module.Basis Idx ℝ (TangentSpace I x))
    (horth : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (v w : TangentSpace I x) :
    roughLap0SField g (tensor0SFieldProduct ∞ (duSec f hf) (duSec f hf)) x (vec2 v w) =
      roughLap0SField g (duSec f hf) x (fun _ : Fin 1 => v) * mvfderiv (I := I) f x w +
      mvfderiv (I := I) f x v * roughLap0SField g (duSec f hf) x (fun _ : Fin 1 => w) +
      2 * ∑ i, hessFun g f x (basis i) v * hessFun g f x (basis i) w := by
  have h := congrArg (fun T : Tensor0SSpace 2 I x => T (vec2 v w))
    (roughLap0SField_product g (duSec f hf) (duSec f hf) x basis horth)
  have hv : vec2 v w ∘ Fin.castAdd 1 = (fun _ : Fin 1 => v) := by
    ext i; fin_cases i; rfl
  have hw : vec2 v w ∘ Fin.natAdd 1 = (fun _ : Fin 1 => w) := by
    ext i; fin_cases i; rfl
  have hh (a b : TangentSpace I x) :
      metricNabla0S g (duSec f hf) x (Fin.cons a (fun _ : Fin 1 => b)) =
        hessFun g f x a b := by
    have he : Fin.cons a (fun _ : Fin 1 => b) = vec2 a b := by
      ext i; fin_cases i <;> rfl
    rw [he]
    change hessianSec (metricCov g) (metricCov_smooth g) f hf x (vec2 a b) = _
    rw [hessianSec_eq_hessTensorAt, hessTensorAt_apply]
  simpa only [Tensor0SSpace.add_apply, Tensor0SSpace.product_apply, hv, hw,
    Tensor0SSpace.smul_apply, Tensor0SSpace.sum_apply, tensor0S_curry_apply_cons,
    hh, duSec_apply f hf x, differential1FormFun_apply_eq_mvfderiv f x, smul_eq_mul] using h
end RicciFlow.Geometry.Operator
