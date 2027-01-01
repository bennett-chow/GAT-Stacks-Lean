/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RegularMetric
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Exterior

/-! # Normalized equations on the regular manifold of an isolated soliton orbifold -/

noncomputable section
open Set Filter Manifold Topology DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.CheegerGromovCompactness
open BryantBlueprint
open scoped Manifold ContDiff Topology
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

@[simp] theorem Atlas.regularParam_origin (A : Atlas X) (x : A.regularOpen) :
    A.regularParam x (A.chart x.val).origin = x := Subtype.ext (A.center x.val)

/-- The ordinary smooth potential on the entire regular manifold. -/
def SmoothFunction.regularPotential (f : SmoothFunction A) : C^∞⟮model, A.regularOpen; ℝ⟯ := by
  refine ⟨fun x => f x.val, fun x => ?_⟩
  let F := A.regularParam x
  let z := (A.chart x.val).origin
  have h := A.regularParam_local x z
  have he : F z = x := A.regularParam_origin x
  rw [← he]
  have hs := (f.lift x.val).contMDiff.contMDiffAt.comp (F z) h.contMDiffAt_localInverse
  apply hs.congr_of_eventuallyEq
  filter_upwards [h.localInverse_eventuallyEq_right] with y hy
  exact congrArg (fun u : A.regularOpen => f u.val) hy.symm

variable [T3Space X] [SecondCountableTopology X] {g : RiemannianMetric A} {f : SmoothFunction A}

/-- The lifted metric agrees with the pullback on every regular centered ball. -/
theorem RiemannianMetric.regularPull (g : RiemannianMetric A) (x : A.regularOpen) :
    localPullMetric g.regularMetric (A.regularParam x) (A.regularParam_local x) = g.lift x.val := by
  apply SmoothRiemannianMetric.ext_inner
  intro z a b
  exact g.regularMetric_param x z a b

/-- The ordinary regular metric computes the same scalar curvature as every
regular centered chart. -/
theorem RiemannianMetric.regularScalar (g : RiemannianMetric A) (x : A.regularOpen) :
    metricScalarAt g.regularMetric x = g.scalar x.val := by
  let _ : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  let _ : LocallyCompactSpace (A.chart x.val).Domain := ChartedSpace.locallyCompactSpace V _
  have h := metricScalarAt_localPull g.regularMetric (A.regularParam x) (A.regularParam_local x)
    (A.chart x.val).origin
  rw [g.regularPull, A.regularParam_origin] at h
  exact h.symm

/-- The raw steady equation descends from all uniformizing balls to the
regular manifold before any choice of Hamilton normalization. -/
theorem RiemannianMetric.steady_regular_of_lifts
    (hs : ∀ p, gradientRicciSoliton (g.lift p) (-(f.lift p)) 0) :
    gradientRicciSoliton g.regularMetric (-f.regularPotential) 0 := by
  let _ : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  intro x a b
  let F := A.regularParam x
  let z := (A.chart x.val).origin
  have hx : F z = x := A.regularParam_origin x
  revert a b
  rw [← hx]
  intro a b
  let D := (A.regularParam_local x z).mfderivToContinuousLinearEquiv (by simp)
  obtain ⟨u, hu⟩ := D.surjective a
  obtain ⟨v, hv⟩ := D.surjective b
  have hsrc := hs x.val z u v
  have hneg : (fun y => -(f.lift x.val y)) = (⇑(-f.regularPotential) ∘ F) := rfl
  change ricciTensor (g.lift x.val) z u v +
    hessFun (g.lift x.val) (fun y => -(f.lift x.val y)) z u v = _ at hsrc
  rw [← g.regularPull, hneg, ricciTensor_localPull, hessFun_localPull,
    localPullMetric_inner] at hsrc
  change mfderiv model model (A.regularParam x) z u = a at hu
  change mfderiv model model (A.regularParam x) z v = b at hv
  rw [hu, hv] at hsrc
  exact hsrc

/-- The soliton equation and Hamilton identity hold on the full regular locus.
The regular metric may be incomplete at the omitted orbifold points. -/
theorem SolitonEquations.regular (hs : SolitonEquations g f) :
    PositiveSolitonChart g.regularMetric f.regularPotential := by
  let _ : LocallyCompactSpace A.regularOpen := ChartedSpace.locallyCompactSpace V _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact RiemannianMetric.steady_regular_of_lifts (fun p => (hs p).soliton)
  · intro x
    let F := A.regularParam x
    let z := (A.chart x.val).origin
    have h := A.regularParam_local x z
    have he := normGradSqFun_eq_of_pullback_inner (g.lift x.val) g.regularMetric F z
      (h.mdifferentiableAt (by simp)) (fun a b => (g.regularMetric_param x z a b).symm)
      (h.mfderivToContinuousLinearEquiv (by simp)).surjective f.regularPotential
      (f.regularPotential.contMDiff.mdifferentiable (by simp) _)
    have hident := (hs x.val).hamilton z
    change g.scalar x.val + normGradSqFun (g.lift x.val) (f.regularPotential ∘ F) z = 1 at hident
    rw [he, show F z = x from A.regularParam_origin x] at hident
    rw [g.regularScalar]
    exact hident
  · intro x
    change 0 ≤ f x.val
    simpa only [SmoothFunction.lift_apply, A.center] using
      (hs x.val).potential_nonneg (A.chart x.val).origin
  · intro x
    rw [g.regularScalar]
    exact (hs x.val).scalar_pos _

end BryantOrbifold
