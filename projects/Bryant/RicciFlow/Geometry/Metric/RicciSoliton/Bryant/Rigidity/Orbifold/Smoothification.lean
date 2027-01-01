/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.PositiveMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Conformal
import DifferentialGeometry.Geometry.Metric.Pullback.Cross

/-! # Smoothification after orbifold mass rigidity

The Euclidean Riemannian isometry supplies a global coordinate chart on the original
space. All old uniformizing charts become ordinary smooth local diffeomorphisms.
The global potential descends smoothly in these coordinates. Undoing the same
conformal factor recovers the original metric on every pair of lifted tangent vectors. -/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X} {g h : RiemannianMetric A}

namespace EuclideanIsometry

/-- Use the mass isometry itself as the global coordinate chart. -/
abbrev charted (e : EuclideanIsometry h) : ChartedSpace V X :=
  e.map.toOpenPartialHomeomorph.singletonChartedSpace rfl

/-- The smooth structure for this global chart. -/
theorem manifold (e : EuclideanIsometry h) :
    let _ := e.charted
    IsManifold model ∞ X := e.map.toOpenPartialHomeomorph.isManifold_singleton rfl

/-- The one and the same mass isometry as a diffeomorphism for the induced atlas. -/
def diffeo (e : EuclideanIsometry h) :
    let _ := e.charted
    X ≃ₘ⟮model, model⟯ V := by
  let _ := e.charted
  let _ := e.manifold
  refine ⟨e.map.toEquiv, ?_, ?_⟩
  · intro x
    have hc := contMDiffOn_chart (I := model) (n := ∞) (x := x)
    exact hc.contMDiffAt ((chartAt V x).open_source.mem_nhds (mem_chart_source V x))
  · intro y
    have hc := contMDiffOn_chart_symm (I := model) (n := ∞) (x := e.map.symm y)
    exact hc.contMDiffAt ((chartAt V (e.map.symm y)).open_target.mem_nhds (show
      y ∈ (chartAt V (e.map.symm y)).target from Set.mem_univ _))

@[simp] theorem diffeo_apply (e : EuclideanIsometry h) (x : X) : e.diffeo x = e.map x := rfl

/-- Original, unquotiented chart projections are smooth local diffeomorphisms for the
induced metric atlas. This compares the smooth structures themselves. -/
theorem projection_localDiffeomorph (e : EuclideanIsometry h) (p : X) :
    let _ := e.charted
    IsLocalDiffeomorph model model ∞ (A.chart p).project := by
  let _ := e.charted
  let _ := e.manifold
  change ∀ z : (A.chart p).Domain, IsLocalDiffeomorphAt model model ∞ (A.chart p).project z
  intro z
  have hmap := (e.smooth_lift p z).comp model X (e.diffeo.symm.isLocalDiffeomorph _)
  have he : e.diffeo.symm ∘ (e.map ∘ (A.chart p).project) = (A.chart p).project := by
    funext u
    exact e.map.symm_apply_apply _
  rw [he] at hmap
  exact hmap

/-- An orbifold-smooth scalar becomes an ordinary smooth scalar in the mass coordinates. -/
def euclideanFunction (e : EuclideanIsometry h) (f : SmoothFunction A) : C^∞⟮model, V; ℝ⟯ := by
  refine ⟨fun y => f (e.map.symm y), ?_⟩
  intro y
  let p := e.map.symm y
  let z := (A.chart p).origin
  let Ψ := e.map ∘ (A.chart p).project
  have hΨ : IsLocalDiffeomorphAt model model ∞ Ψ z := e.smooth_lift p z
  have hy : Ψ z = y := (congrArg e.map (A.center p)).trans (e.map.apply_symm_apply y)
  have hF := (f.lift p).contMDiff.contMDiffAt.comp (Ψ z) hΨ.contMDiffAt_localInverse
  rw [← hy]
  apply hF.congr_of_eventuallyEq
  filter_upwards [hΨ.localInverse_eventuallyEq_right] with x hx
  change Ψ (hΨ.localInverse x) = x at hx
  change f (e.map.symm x) = f ((A.chart p).project (hΨ.localInverse x))
  exact congrArg f (e.map.symm_apply_eq.mpr hx.symm)

@[simp] theorem euclideanFunction_apply (e : EuclideanIsometry h) (f : SmoothFunction A) (x : X) :
    e.euclideanFunction f (e.map x) = f x := by
  change f (e.map.symm (e.map x)) = f x
  rw [e.map.symm_apply_apply]

/-- Original metric recovered in Euclidean coordinates by undoing the conformal exponent. -/
def originalMetric (exponent : SmoothFunction A) (e : EuclideanIsometry (g.conformal exponent)) :
    SmoothRiemannianMetric model V :=
  conformalMetricOfContDiff (euclideanMetric (E := V)) (fun y => -e.euclideanFunction exponent y)
    (e.euclideanFunction exponent).contMDiff.neg

/-- The tensor recovered in the mass chart agrees with the original orbifold metric
on all chart lifts. Both slot derivatives use that same global coordinate map. -/
theorem originalMetric_pullback (exponent : SmoothFunction A)
    (e : EuclideanIsometry (g.conformal exponent)) (p : X) (z : (A.chart p).Domain)
    (v w : TangentSpace model z) :
    let D := mfderiv model model (e.map ∘ (A.chart p).project) z
    (g.lift p).inner z v w =
      (e.originalMetric exponent).inner (e.map ((A.chart p).project z)) (D v) (D w) := by
  have hmet := e.isometric_lift p z v w
  dsimp only at hmet ⊢
  rw [RiemannianMetric.conformal_inner] at hmet
  change _ = Real.exp (2 * - e.euclideanFunction exponent (e.map ((A.chart p).project z))) *
    (euclideanMetric (E := V)).inner _ _ _
  rw [euclideanFunction_apply, ← hmet, ← mul_assoc, ← Real.exp_add]
  simp

end EuclideanIsometry

end BryantOrbifold
