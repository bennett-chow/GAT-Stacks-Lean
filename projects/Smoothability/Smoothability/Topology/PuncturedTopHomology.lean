/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.PuncturingHomology
public import Smoothability.Topology.LocalDegree
public import IndexTheory.Donaldson.CapDuality

/-! # Top-degree homology of a punctured closed simply connected four-manifold -/

public section
noncomputable section

open Set DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- Actual integral degree-one cohomology vanishes on every simply connected space. -/
theorem integralCohomologyOne_subsingleton (X : Type) [TopologicalSpace X]
    [SimplyConnectedSpace X] : Subsingleton (integralSingularCohomology 1 X) := by
  apply (integralSingularCohomology_one_vanishing_iff X).mpr
  intro φ hφ
  apply integralCocycle_eq_coboundary_of_evaluation_eq_zero φ
  intro z
  obtain ⟨c, rfl⟩ := (integralSingularCycleClass_eq_zero_iff 0 X z).mp
    (integralHomology_one_eq_zero _)
  exact integralCocycleEvaluation_boundary 0 φ hφ c

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [SimplyConnectedSpace M]

/-- Cap duality gives actual integral third-homology vanishing on the closed input. -/
theorem integralHomologyThree_subsingleton : Subsingleton (integralSingularHomology 3 M) := by
  let := integralCohomologyOne_subsingleton M
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 M
  exact (integralSingularCohomologyCapProduct_bijective_of_chartedSpace_of_local_generators
    (E := Model4) 1 3 (by simp [Model4]) u hu).surjective.subsingleton

/-- The actual top-degree absolute-to-local map is an isomorphism at every point. -/
theorem integralAbsoluteToLocalFour_bijective (p : M) :
    Function.Bijective (integralAbsoluteToRelative 4 ({p}ᶜ : Set M)) := by
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 M
  exact integralAbsoluteToRelative_bijective_of_local_generators
    (E := Model4) 4 (by simp [Model4]) u hu p

/-- The actual third homology of a once-punctured closed simply connected TOP
four-manifold vanishes, including torsion. -/
theorem integralHomologyThree_punctured_subsingleton (p : M) :
    Subsingleton (integralSingularHomology 3 ↥({p}ᶜ : Set M)) := by
  let := integralHomologyThree_subsingleton (M := M)
  apply (subsingleton_iff_forall_eq 0).mpr
  intro a
  have hz : integralSingularHomologyMap 3 (singularSubspaceInclusion ({p}ᶜ : Set M)) a = 0 :=
    Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (integralRelative_exact_subspace 3 ({p}ᶜ : Set M) a).mp hz
  obtain ⟨c, hc⟩ := (integralAbsoluteToLocalFour_bijective p).surjective b
  have hb0 : integralRelativeConnecting 3 ({p}ᶜ : Set M) b = 0 :=
    (integralRelative_exact_relative 3 ({p}ᶜ : Set M) b).mpr ⟨c, hc⟩
  exact hb.symm.trans hb0

/-- The actual fourth homology of a once-punctured closed simply connected TOP
four-manifold vanishes. The proof uses the pair sequence and local excision. -/
theorem integralHomologyFour_punctured_subsingleton (p : M) :
    Subsingleton (integralSingularHomology 4 ↥({p}ᶜ : Set M)) := by
  let := integralManifoldLocal_subsingleton Model4 2 5 (by simp [Model4]) (by omega) M p
  apply (subsingleton_iff_forall_eq 0).mpr
  intro a
  have hz : integralSingularHomologyMap 4 (singularSubspaceInclusion ({p}ᶜ : Set M)) a = 0 := by
    apply (integralAbsoluteToLocalFour_bijective p).injective
    rw [map_zero]
    exact (integralRelative_exact_absolute 4 ({p}ᶜ : Set M) _).mpr ⟨a, rfl⟩
  obtain ⟨b, hb⟩ := (integralRelative_exact_subspace 4 ({p}ᶜ : Set M) a).mp hz
  rw [Subsingleton.elim b 0, map_zero] at hb
  exact hb.symm

end Smoothability
