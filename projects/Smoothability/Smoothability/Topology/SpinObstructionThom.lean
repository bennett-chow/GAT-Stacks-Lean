/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.MetricChartPullback
public import Smoothability.Topology.SpinThomComparison
public import Smoothability.Topology.SpinRefinementIndependence

/-! # Vanishing of the original Spin obstruction implies vanishing of the Thom square

The constructed obstruction produces genuine Spin cocycles on its actual refined
cover. Reindexing the original normalized charts identifies their transition
cochain with the restricted original cochain, so the original bundle's Thom
square vanishes by the actual Spin-frame comparison. No change of vector bundle,
original topology, Thom class, or desired comparison is supplied as a premise.
-/

public section
noncomputable section

open Bundle Set TauCeti TopologicalSpace
open scoped Bundle

namespace Smoothability.OrientedMetricBundleChart

variable {B : Type} [TopologicalSpace B] [CompactSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  {P : ∀ x, QuadraticForm ℝ (E x)} {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}
  {ι : Type} (U : ι → Opens B)
  (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)

local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)
local notation "T" => thomPair F E

/-- Vanishing on an actual contractible Spin refinement forces the square of
every original rank-four mod-two Thom class to vanish. The base need only be
compact and locally path connected once the actual refinement is supplied. -/
theorem relativeSqTwoFour_eq_zero_of_spinCoverRefinement_obstruction_eq_zero
    [LocallyPathConnectedSpace B]
    (D : SpinCoverRefinement U 4 (transitionCochain U e he))
    (hF : Module.finrank ℝ F = 4)
    (u : (T).singularCohomology R₂ (ZMod 2) R₂ (Module.finrank ℝ F))
    (hu : IsThomClass F E u)
    (hzero : D.obstruction (transitionCochain_isCocycle U e he) = 0) :
    relativeSqTwoFour T (hF ▸ u) = 0 := by
  obtain ⟨l, hlp, hl⟩ :=
    (D.obstruction_eq_zero_iff (transitionCochain_isCocycle U e he)).mp hzero
  have hp : ∀ (a : Fin 2 → B)
      (x : cechOverlap (fun j => (D.cover j : Set B)) a),
      (CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom (l a x) =
        transitionCochain D.cover (fun j => e (D.index j))
          (fun j _ hx => he (D.index j) (D.subset j hx)) a x := by
    intro a x
    exact (hlp a x).trans (congrArg (fun g => g a x)
      (transitionCochain_spinCoverRefinement U e he D)).symm
  exact relativeSqTwoFour_eq_zero_of_spinCocycle D.cover D.isCover
    (fun j => e (D.index j)) (fun j _ hx => he (D.index j) (D.subset j hx))
    l hl hp hF u hu

section Manifold

variable (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
  [ChartedSpace A B] [T2Space B] (hU : ⋃ i, (U i : Set B) = univ)

/-- For the actual normalized transition cocycle of an original compact real
manifold bundle, vanishing of its constructed singular Spin obstruction forces
the square of every original rank-four mod-two Thom class to vanish. -/
theorem relativeSqTwoFour_eq_zero_of_manifoldSpinTransitionObstruction_eq_zero
    (hF : Module.finrank ℝ F = 4)
    (u : (T).singularCohomology R₂ (ZMod 2) R₂ (Module.finrank ℝ F))
    (hu : IsThomClass F E u)
    (hzero : manifoldSpinTransitionObstruction A U 4 (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) hU = 0) :
    relativeSqTwoFour T (hF ▸ u) = 0 := by
  let : LocallyPathConnectedSpace B := ChartedSpace.locallyPathConnectedSpace A B
  obtain ⟨D⟩ := nonempty_spinCoverRefinement A U hU 4 (transitionCochain U e he)
  have hD : D.obstruction (transitionCochain_isCocycle U e he) = 0 :=
    (manifoldSpinTransitionObstruction_eq A U 4 (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) hU D).symm.trans hzero
  exact relativeSqTwoFour_eq_zero_of_spinCoverRefinement_obstruction_eq_zero
    U e he D hF u hu hD

/-- The canonical original mod-two Thom class has square zero when the actual
normalized chart transition obstruction vanishes. Its model's finite dimension
is derived from the stated rank, including when the base is empty. -/
theorem relativeSqTwoFour_modTwoThomClass_eq_zero_of_manifoldSpinTransitionObstruction_eq_zero
    [VectorBundle ℝ F E] (hF : Module.finrank ℝ F = 4)
    (hzero : manifoldSpinTransitionObstruction A U 4 (transitionCochain U e he)
      (transitionCochain_isCocycle U e he) hU = 0) :
    let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
    relativeSqTwoFour T (hF ▸ modTwoThomClass F E) = 0 := by
  let : FiniteDimensional ℝ F := .of_finrank_pos (by rw [hF]; decide)
  exact relativeSqTwoFour_eq_zero_of_manifoldSpinTransitionObstruction_eq_zero
    U e he A hU hF (modTwoThomClass F E) (isThomClass_modTwoThomClass F E) hzero

end Manifold
end Smoothability.OrientedMetricBundleChart
