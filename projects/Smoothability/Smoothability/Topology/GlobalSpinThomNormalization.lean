/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SphereSpinThomNormalization
public import Smoothability.Topology.SphereThomSquareDetection

/-! # Global vanishing normalization of the original Thom square and Spin obstruction

The original normalized metric charts pull back along each actual sphere map.
Their transition obstruction is the original cohomology pullback, by the proved
actual chart transition equation and obstruction naturality. The original
sphere normalization and the two existing sphere-detection theorems then give
the global zero criterion. No equality of characteristic classes is assumed.
-/

public section
noncomputable section

open Bundle Set TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability

/-- Pullback retains the original additive groups as a fibre family. -/
local instance normalizationPullbackAddCommGroupFamily {B X : Type} (E : B → Type)
    [∀ x, AddCommGroup (E x)] (f : X → B) :
    ∀ x, AddCommGroup ((f *ᵖ E) x) := fun x => inferInstanceAs (AddCommGroup (E (f x)))

/-- Pullback retains the original real modules as a fibre family. -/
local instance normalizationPullbackModuleFamily {B X : Type} (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] (f : X → B) :
    ∀ x, Module ℝ ((f *ᵖ E) x) := fun x => inferInstanceAs (Module ℝ (E (f x)))

namespace OrientedMetricBundleChart

variable (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
  {B : Type} [TopologicalSpace B] [ChartedSpace A B] [T2Space B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {ι : Type} (U : ι → Opens B) (hU : ⋃ i, (U i : Set B) = univ)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)

/-- The obstruction of actual pulled-back original metric charts is exactly the
original obstruction's cohomology pullback. No transition equation is supplied
by the caller, and no simple-connectivity or rank premise is needed here. -/
theorem manifoldSpinTransitionObstruction_chartPullback
    (A' : Type) [NormedAddCommGroup A'] [NormedSpace ℝ A']
    {X : Type} [TopologicalSpace X] [ChartedSpace A' X] [T2Space X] [CompactSpace X]
    (f : C(X, B)) :
    manifoldSpinTransitionObstruction A' (fun i => Opens.comap f (U i)) 4
        (transitionCochain (fun i => Opens.comap f (U i)) (fun i => (e i).pullback f)
          (fun i _ hx => he i hx))
        (transitionCochain_isCocycle (fun i => Opens.comap f (U i))
          (fun i => (e i).pullback f) (fun i _ hx => he i hx))
        (opens_preimage_isCover f U hU) =
      singularModuleCohomologyMap (ZMod 2) 2 f
        (manifoldSpinTransitionObstruction A U 4 (transitionCochain U e he)
          (transitionCochain_isCocycle U e he) hU) := by
  have hcochain := transitionCochain_pullback U e he f
  have hnatural := manifoldSpinTransitionObstruction_natural A'
    (fun i => Opens.comap f (U i)) U 4 f id (fun _ _ hx => hx)
    (transitionCochain U e he) (transitionCochain_isCocycle U e he) A
    (opens_preimage_isCover f U hU) hU
  have hcongr := manifoldSpinTransitionObstruction_congr A'
    (fun i => Opens.comap f (U i)) (opens_preimage_isCover f U hU) 4
    (transitionCochain (fun i => Opens.comap f (U i)) (fun i => (e i).pullback f)
      (fun i _ hx => he i hx))
    (cechCoveredPullback (fun i => ((Opens.comap f (U i) : Opens X) : Set X))
      (fun i => (U i : Set B)) f id (fun _ _ hx => hx) 1 (transitionCochain U e he))
    (transitionCochain_isCocycle (fun i => Opens.comap f (U i))
      (fun i => (e i).pullback f) (fun i _ hx => he i hx))
    ((transitionCochain_isCocycle U e he).coveredPullback
      (fun i => ((Opens.comap f (U i) : Opens X) : Set X)) (fun i => (U i : Set B))
      f id (fun _ _ hx => hx) (transitionCochain U e he)) hcochain
  exact hcongr.trans hnatural

/-- On a compact Hausdorff simply connected real charted base, the canonical
original rank-four Thom square vanishes exactly when the constructed obstruction
of the actual normalized original chart transitions vanishes. The actual sphere
pullbacks use the standard two-dimensional real sphere atlas on both sides. -/
theorem relativeSqTwoFour_modTwoThomClass_eq_zero_iff_manifoldSpinTransitionObstruction_eq_zero
    [SimplyConnectedSpace B] [VectorBundle ℝ F E] (hF : Module.finrank ℝ F = 4) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    relativeSqTwoFour (thomPair F E) (hF ▸ modTwoThomClass F E) = 0 ↔
      manifoldSpinTransitionObstruction A U 4 (transitionCochain U e he)
        (transitionCochain_isCocycle U e he) hU = 0 := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  dsimp only
  rw [relativeSqTwoFour_modTwoThomClass_eq_zero_iff_sphere_pullback F E hF,
    singularCohomologyTwo_eq_zero_iff_sphere_pullback]
  apply forall_congr'
  intro f
  have hsphere := relativeSqTwoFour_modTwoThomClass_eq_zero_iff_sphereSpinObstruction_eq_zero
    (fun i => Opens.comap f (U i)) (opens_preimage_isCover f U hU)
    (fun i => (e i).pullback f) (fun i _ hx => he i hx) hF
  rw [manifoldSpinTransitionObstruction_chartPullback A U hU e he
    (EuclideanSpace ℝ (Fin 2)) f] at hsphere
  exact hsphere

end OrientedMetricBundleChart
end Smoothability
