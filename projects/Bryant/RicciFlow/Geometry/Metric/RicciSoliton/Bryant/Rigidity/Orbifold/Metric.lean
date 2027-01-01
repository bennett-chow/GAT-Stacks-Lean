/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Chart
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.SolitonCalculus
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
import DifferentialGeometry.Geometry.Curvature.RicciRestriction

/-! # Riemannian metrics and smooth functions on an isolated four-orbifold

Metric coefficients agree by pullback across changes of uniformizing coordinates.
Scalar curvature is defined in the centered chart. Its value in every other chart
then follows by naturality, so local curvature equations concern a single function
on the underlying topological space. -/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- A metric consists of smooth invariant chart metrics with their tensorial overlap law. -/
structure RiemannianMetric (A : Atlas X) where
  lift : ∀ p, SmoothRiemannianMetric model (A.chart p).Domain
  invariant : ∀ p, ∀ γ : (A.chart p).group, ∀ z : (A.chart p).Domain,
    ∀ v w : V, (lift p).inner ((A.chart p).move γ.val z) (γ.val v) (γ.val w) =
      (lift p).inner z v w
  change_inner : ∀ p q u v (T : Change (A.chart p) (A.chart q) u v),
    ∀ z ∈ T.lift.source, ∀ a b : TangentSpace model z,
      (lift p).inner z a b = (lift q).inner (T.lift z)
        (mfderiv model model T.lift z a) (mfderiv model model T.lift z b)

/-- A global orbifold scalar is smooth when each uniformizing pullback is smooth. -/
structure SmoothFunction (A : Atlas X) where
  value : X → ℝ
  smooth_lift : ∀ p, ContMDiff model 𝓘(ℝ, ℝ) ∞ (value ∘ (A.chart p).project)

instance : CoeFun (SmoothFunction A) (fun _ => X → ℝ) := ⟨SmoothFunction.value⟩

def SmoothFunction.lift (f : SmoothFunction A) (p : X) : C^∞⟮model, (A.chart p).Domain; ℝ⟯ :=
  ⟨_, f.smooth_lift p⟩

@[simp] theorem SmoothFunction.lift_apply (f : SmoothFunction A) (p : X)
    (z : (A.chart p).Domain) : f.lift p z = f ((A.chart p).project z) := rfl

theorem Atlas.continuous_of_charts {Y : Type*} [TopologicalSpace Y] (A : Atlas X) (F : X → Y)
    (h : ∀ p, Continuous (F ∘ (A.chart p).project)) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc := (h p).continuousAt (x := (A.chart p).origin)
  change Tendsto (F ∘ (A.chart p).project) _ (𝓝 (F ((A.chart p).project (A.chart p).origin))) at hc
  rw [← tendsto_map'_iff, (A.chart p).open_project.map_nhds_eq
    (A.chart p).continuous_project.continuousAt, A.center] at hc
  exact hc

theorem SmoothFunction.continuous (f : SmoothFunction A) : Continuous f := by
  apply A.continuous_of_charts
  exact fun p => (f.smooth_lift p).continuous

namespace RiemannianMetric

/-- Scalar curvature of the metric at an orbifold point. -/
def scalar (g : RiemannianMetric A) (p : X) : ℝ :=
  metricScalarAt (g.lift p) (A.chart p).origin

theorem scalar_change (g : RiemannianMetric A) (p q : X) (u : (A.chart p).Domain)
    (v : (A.chart q).Domain) (T : Change (A.chart p) (A.chart q) u v) :
    metricScalarAt (g.lift p) u = metricScalarAt (g.lift q) v := by
  let U : TopologicalSpace.Opens (A.chart p).Domain := ⟨T.lift.source, T.lift.open_source⟩
  let u' : U := ⟨u, T.source⟩
  have h := metricScalarAt_eq_of_partialDiffeomorph_restriction T.lift U
    (Subset.rfl) ((g.lift p).restrictOpen U) (g.lift q)
    (fun z a b => g.change_inner p q u v T z.val z.property a b) u'
  rw [metricScalarAt_restrictOpen] at h
  change metricScalarAt (g.lift p) u = metricScalarAt (g.lift q) (T.lift u) at h
  rwa [T.at_base] at h

@[simp] theorem scalar_project (g : RiemannianMetric A) (p : X) (z : (A.chart p).Domain) :
    g.scalar ((A.chart p).project z) = metricScalarAt (g.lift p) z := by
  let q := (A.chart p).project z
  obtain ⟨T⟩ := A.compatible p q z (A.chart q).origin (A.center q).symm
  exact (g.scalar_change p q z (A.chart q).origin T).symm

theorem continuous_scalar (g : RiemannianMetric A) : Continuous g.scalar := by
  apply A.continuous_of_charts
  intro p
  have heq : g.scalar ∘ (A.chart p).project = metricScalarAt (g.lift p) :=
    funext (g.scalar_project p)
  rw [heq]
  exact (metricScalar_smooth _).continuous

end RiemannianMetric

/-- The local soliton equations for a single global metric and potential. -/
def SolitonEquations (g : RiemannianMetric A) (f : SmoothFunction A) : Prop :=
  ∀ p, PositiveSolitonChart (g.lift p) (f.lift p)

end BryantOrbifold
