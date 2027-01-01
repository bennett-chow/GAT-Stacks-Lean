/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Metric
import DifferentialGeometry.Geometry.Operator.GradientPullback

/-! # The gradient energy as a smooth orbifold function -/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- The gradient energy computed in any chart lift over the point. -/
theorem RiemannianMetric.gradientEnergy_change (g : RiemannianMetric A) (f : SmoothFunction A)
    (p q : X) (u : (A.chart p).Domain) (v : (A.chart q).Domain)
    (T : Change (A.chart p) (A.chart q) u v) :
    normGradSqFun (g.lift p) (f.lift p) u = normGradSqFun (g.lift q) (f.lift q) v := by
  have hloc := T.lift.isLocalDiffeomorphAt model model ∞ T.source
  have h := normGradSqFun_eq_of_pullback_inner (g.lift p) (g.lift q) T.lift u
    (hloc.mdifferentiableAt (by simp)) (g.change_inner p q u v T u T.source)
    (hloc.mfderivToContinuousLinearEquiv (by simp)).surjective (f.lift q)
    ((f.lift q).contMDiff.mdifferentiable (by simp) _)
  have he : (f.lift q ∘ T.lift) =ᶠ[𝓝 u] (f.lift p) := by
    filter_upwards [T.lift.open_source.mem_nhds T.source] with z hz
    exact congrArg f (T.over_base z hz)
  have hd := he.mfderiv_eq (I := model) (I' := 𝓘(ℝ, ℝ))
  simp only [normGradSqFun_def, gradFun_def, hd] at h ⊢
  rwa [T.at_base] at h

/-- The squared norm of the gradient computed in the centered chart. -/
def RiemannianMetric.energy (g : RiemannianMetric A) (f : SmoothFunction A) (p : X) : ℝ :=
  normGradSqFun (g.lift p) (f.lift p) (A.chart p).origin

@[simp] theorem RiemannianMetric.energy_project (g : RiemannianMetric A) (f : SmoothFunction A)
    (p : X) (z : (A.chart p).Domain) :
    g.energy f ((A.chart p).project z) = normGradSqFun (g.lift p) (f.lift p) z := by
  let q := (A.chart p).project z
  obtain ⟨T⟩ := A.compatible p q z (A.chart q).origin (A.center q).symm
  exact (g.gradientEnergy_change f p q z (A.chart q).origin T).symm

/-- The smoothness of gradient energy follows from metric compatibility on chart overlaps. -/
def RiemannianMetric.gradientEnergy (g : RiemannianMetric A) (f : SmoothFunction A) :
    SmoothFunction A where
  value := g.energy f
  smooth_lift p := by
    change ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun z => g.energy f ((A.chart p).project z))
    simp only [g.energy_project]
    exact normGradSqFun_contMDiff _ (f.lift p).contMDiff

end BryantOrbifold
