/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.ProjectivePlaneSphereThomSquare
public import Smoothability.Topology.MetricChartPullback
public import Smoothability.Topology.SpinObstructionThom
public import Smoothability.Topology.TangentMetricFrameExistence
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # An actual nonzero metric sphere reference from the projective-plane tangent bundle

An actual continuous sphere map detects the nonzero original tangent Thom square
of the complex projective plane. A metric, orientation and normalized charts are
constructed on its actual tangent bundle and pulled back along that same map.
The resulting original rank-four bundle on the sphere has nonzero canonical
Thom square and nonzero constructed transition obstruction. The detecting map
is only continuous; no derivative or tangent bundle of the sphere is used.
-/

public section
noncomputable section

open Bundle Set TauCeti TopologicalSpace DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Bundle Manifold

namespace Smoothability.Realization
open OrientedMetricBundleChart

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "TCP²" => (TangentSpace (𝓡 4) : ProjectivePlane → Type)
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

/-- The original pullback fibres retain their actual additive groups. -/
local instance projectivePlanePullbackAddCommGroupFamily (f : C(SphereTwo, ProjectivePlane)) :
    ∀ x, AddCommGroup (((⇑f) *ᵖ TCP²) x) :=
  fun x => inferInstanceAs (AddCommGroup (TCP² (f x)))

/-- The original pullback fibres retain their actual real module structures. -/
local instance projectivePlanePullbackModuleFamily (f : C(SphereTwo, ProjectivePlane)) :
    ∀ x, Module ℝ (((⇑f) *ᵖ TCP²) x) :=
  fun x => inferInstanceAs (Module ℝ (TCP² (f x)))

/-- The nonzero sphere reference is an actual pullback of `TCP²`, with a common
metric and orientation inherited from the original tangent bundle, normalized
original charts on an actual open cover, and nonzero original Thom square and
Spin transition obstruction. All reference data are constructed internally. -/
theorem exists_sphere_projectivePlane_pullback_metric_reference :
    ∃ f : C(SphereTwo, ProjectivePlane),
      ∃ g : ContinuousRiemannianMetric Model4 TCP²,
        ∃ o : VectorBundleOrientation Model4 TCP² (Fin 4),
          ∃ U : ProjectivePlane → Opens SphereTwo,
            ∃ e : ProjectivePlane →
                OrientedMetricBundleChart Model4 ((⇑f) *ᵖ TCP²)
                  (fun x => (g.inner (f x)).toBilinForm.toQuadraticMap)
                  (fun x => o (f x)),
              ∃ he : ∀ i, (U i : Set SphereTwo) ⊆ (e i).chart.baseSet,
                ∃ hU : ⋃ i, (U i : Set SphereTwo) = univ,
                  relativeSqTwoFour (thomPair Model4 ((⇑f) *ᵖ TCP²))
                    (Eq.rec (motive := fun n _ =>
                      ↥((thomPair Model4 ((⇑f) *ᵖ TCP²)).singularCohomology
                        R₂ (ZMod 2) R₂ n))
                      (modTwoThomClass Model4 ((⇑f) *ᵖ TCP²))
                      (show Module.finrank ℝ Model4 = 4 by simp [Model4])) ≠ 0 ∧
                    manifoldSpinTransitionObstruction (EuclideanSpace ℝ (Fin 2)) U 4
                      (OrientedMetricBundleChart.transitionCochain U e he)
                      (OrientedMetricBundleChart.transitionCochain_isCocycle U e he) hU ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_sphere_projectivePlane_pullback_tangent_thom_square_ne_zero
  obtain ⟨g, o, hc⟩ := exists_tangent_continuousRiemannianMetric_orientation_charts
    (I := 𝓡 4) (M := ProjectivePlane) (by simp)
  choose c hc using hc
  let U : ProjectivePlane → Opens SphereTwo := fun i =>
    Opens.comap f ⟨(c i).chart.baseSet, (c i).chart.open_baseSet⟩
  let e : ProjectivePlane →
      OrientedMetricBundleChart Model4 ((⇑f) *ᵖ TCP²)
        (fun x => (g.inner (f x)).toBilinForm.toQuadraticMap) (fun x => o (f x)) :=
    fun i => (c i).pullback f
  have he : ∀ i, (U i : Set SphereTwo) ⊆ (e i).chart.baseSet := fun _ _ hx => hx
  have hU : ⋃ i, (U i : Set SphereTwo) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨f x, hc (f x)⟩
  refine ⟨f, g, o, U, e, he, hU, hf, ?_⟩
  intro hzero
  exact hf
    (relativeSqTwoFour_modTwoThomClass_eq_zero_of_manifoldSpinTransitionObstruction_eq_zero
      U e he (EuclideanSpace ℝ (Fin 2)) hU (by simp [Model4]) hzero)

end Smoothability.Realization
