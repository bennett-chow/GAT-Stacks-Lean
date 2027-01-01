/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientedMetricBundleChart
public import Smoothability.Topology.SpinFourSphereCode
public import Smoothability.Topology.SpinRefinementIndependence
public import Smoothability.Topology.ModTwoThomClass
public import Smoothability.Topology.TrivialThomSquare
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # The original trivial rank-four sphere bundle as a zero reference

The actual global trivialization preserves the standard positive quadratic form
and orientation. Its original transition cochain is the identity, with an
explicit constant identity Spin cocycle lift. This proves vanishing of its
constructed singular Spin obstruction. Independently, the original canonical
Thom class has zero square by the trivial-bundle Thom theorem.
-/

public section
noncomputable section
open Bundle CategoryTheory TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability.SphereTrivialMetricReference

/-- The original rank-four real model. -/
abbrev Model := Fin 4 → ℝ

/-- The original trivial vector bundle over the standard two-sphere. -/
abbrev Fiber := Bundle.Trivial Sphere2 Model

/-- The specified positive quadratic form in each original fibre. -/
@[expose] def form : ∀ x : Sphere2, QuadraticForm ℝ (Fiber x) :=
  fun _ => realCliffordForm 4 0

/-- The standard orientation of each original fibre. -/
@[expose] def orientation : ∀ x : Sphere2, Orientation ℝ (Fiber x) (Fin 4) :=
  fun _ => Module.Basis.orientation (Pi.basisFun ℝ (Fin 4))

/-- The original bundle has actual rank four. -/
theorem rank : Module.finrank ℝ Model = 4 := by simp [Model]

/-- A single full open set covers the original sphere. -/
@[expose] def cover : Unit → Opens Sphere2 := fun _ => ⊤

/-- The specified full open set is an actual cover. -/
theorem isCover : (⋃ i, (cover i : Set Sphere2)) = Set.univ := by
  ext x
  simp [cover]

/-- The actual global trivialization is normalized for the specified metric
and orientation, with identity model coordinates. -/
@[expose] def chart : OrientedMetricBundleChart Model Fiber form orientation where
  chart := Bundle.Trivial.trivialization Sphere2 Model
  linear := inferInstance
  model := ContinuousLinearEquiv.refl ℝ Model
  metric := by
    intro x hx v
    rfl
  orientation := by
    intro x hx
    have hc :
        (((Bundle.Trivial.trivialization Sphere2 Model).continuousLinearEquivAt ℝ x hx).trans
          (ContinuousLinearEquiv.refl ℝ Model)).toLinearEquiv = LinearEquiv.refl ℝ Model := by
      apply LinearEquiv.ext
      intro v
      rfl
    rw [hc, Orientation.map_refl]
    rfl

/-- The actual normalized chart is global. -/
theorem chart_baseSet : chart.chart.baseSet = Set.univ := rfl

/-- The actual normalized coordinates are the identity on each original fibre. -/
theorem chart_coordinates (x : Sphere2) (hx : x ∈ chart.chart.baseSet) :
    chart.coordinates x hx = ContinuousLinearEquiv.refl ℝ Model := by
  apply ContinuousLinearEquiv.ext
  funext v
  rfl

/-- The normalized chart family on the specified one-set cover. -/
@[expose] def charts : Unit → OrientedMetricBundleChart Model Fiber form orientation :=
  fun _ => chart

/-- Each cover set lies in its actual original chart domain. -/
theorem chartContains (i : Unit) : (cover i : Set Sphere2) ⊆ (charts i).chart.baseSet := by
  intro x _
  exact Set.mem_univ x

local notation "SO₄" => QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)
local notation "Spin₄" => spinGroup (realCliffordForm 4 0)

/-- The SO transition cochain is taken from the actual original chart family. -/
@[expose] def transitions : CechContinuousCochain (fun i => (cover i : Set Sphere2)) SO₄ 1 :=
  OrientedMetricBundleChart.transitionCochain cover charts chartContains

/-- The original normalized transitions satisfy the original cocycle convention. -/
theorem transitions_isCocycle : IsCechOneCocycle (fun i => (cover i : Set Sphere2))
    transitions :=
  OrientedMetricBundleChart.transitionCochain_isCocycle cover charts chartContains

/-- Each actual transition is the identity special orthogonal transformation. -/
theorem transitions_apply (a : Fin 2 → Unit)
    (x : cechOverlap (fun i => (cover i : Set Sphere2)) a) : transitions a x = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change chart.coordinates x.val (chartContains _ (x.property 1))
    ((chart.coordinates x.val (chartContains _ (x.property 0))).symm v) = v
  exact (chart.coordinates x.val (chartContains _ (x.property 1))).apply_symm_apply v

/-- The original transition cochain itself is the identity cochain. -/
theorem transitions_eq_one : transitions = 1 := by
  funext a
  apply ContinuousMap.ext
  intro x
  exact transitions_apply a x

/-- A concrete continuous Spin lift on every actual overlap of the same cover. -/
@[expose] def spinLifts :
    CechContinuousCochain (fun i => (cover i : Set Sphere2)) Spin₄ 1 :=
  fun _ => ContinuousMap.const _ 1

/-- The actual constant identity lifts satisfy the Spin cocycle equation. -/
theorem spinLifts_isCocycle :
    IsCechOneCocycle (fun i => (cover i : Set Sphere2)) spinLifts := by
  intro a x
  change (1 : Spin₄) * 1 = 1
  exact one_mul 1

/-- The genuine Spin double cover projects the chosen lifts to the original transitions. -/
theorem spinLifts_projects (a : Fin 2 → Unit)
    (x : cechOverlap (fun i => (cover i : Set Sphere2)) a) :
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom (spinLifts a x) =
      transitions a x := by
  change (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom 1 = transitions a x
  rw [map_one, transitions_apply]

/-- The actual comparison code of the original trivial sphere bundle. -/
@[expose] def code : Multiplicative (ZMod 2) :=
  spinFourSphereBundleCode cover isCover transitions transitions_isCocycle

/-- The original singular Spin obstruction vanishes by its actual identity Spin lift. -/
theorem obstruction_eq_zero :
    manifoldSpinTransitionObstruction (EuclideanSpace ℝ (Fin 2)) cover 4 transitions
      transitions_isCocycle isCover = 0 := by
  rw [manifoldSpinTransitionObstruction_eq_of_lifts
    (EuclideanSpace ℝ (Fin 2)) cover 4 transitions transitions_isCocycle isCover
    spinLifts spinLifts_projects]
  exact spinSingularObstruction_eq_zero_of_cocycle cover isCover 4 transitions
    transitions_isCocycle spinLifts spinLifts_projects spinLifts_isCocycle

/-- Every original Thom class of this concrete rank-four bundle has zero original square. -/
theorem thomSqTwo_eq_zero_of_isThomClass
    (u : (thomPair Model Fiber).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2))
      (Module.finrank ℝ Model))
    (hu : IsThomClass Model Fiber u) :
    relativeSqTwoFour (thomPair Model Fiber)
      (Eq.rec (motive := fun n _ => ↥((thomPair Model Fiber).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n))
      u rank) = 0 :=
  relativeSqTwoFour_eq_zero_of_isThomClass_trivial Sphere2 Model rank u hu

/-- The canonical original Thom square vanishes independently of Spin normalization. -/
theorem thomSqTwo_eq_zero :
    relativeSqTwoFour (thomPair Model Fiber)
      (Eq.rec (motive := fun n _ => ↥((thomPair Model Fiber).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) n))
      (modTwoThomClass Model Fiber) rank) = 0 :=
  thomSqTwo_eq_zero_of_isThomClass _ (isThomClass_modTwoThomClass Model Fiber)

end Smoothability.SphereTrivialMetricReference
