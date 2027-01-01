/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SphereOverlap
public import Smoothability.Topology.PuncturingHomology
public import Smoothability.Topology.IntersectionNaturality

/-! # The actual H² decomposition of a cover by punctured four-manifolds

These theorems consume actual homeomorphisms onto the open pieces and an actual
three-sphere homotopy equivalence for their intersection. They do not construct
the connected sum or assert compatibility with its fundamental class.
-/

public section

noncomputable section

open ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

variable {M N X : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  {U V : Set X}

/-- A space covered by the two punctured manifolds with S³ overlap is simply connected. -/
theorem simplyConnectedSpace_of_puncturedCover
    (p : M) (q : N) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (eU : ↥({p}ᶜ : Set M) ≃ₜ U) (eV : ↥({q}ᶜ : Set N) ≃ₜ V)
    (e : ↥(U ∩ V) ≃ₕ Metric.sphere (0 : Model4) 1) : SimplyConnectedSpace X := by
  have hd : 2 < Module.rank ℝ Model4 := by
    rw [← Module.finrank_eq_rank]
    norm_num [Model4]
  let : SimplyConnectedSpace ↥({p}ᶜ : Set M) :=
    isSimplyConnected_compl_finite hd (Set.finite_singleton p)
  let : SimplyConnectedSpace ↥({q}ᶜ : Set N) :=
    isSimplyConnected_compl_finite hd (Set.finite_singleton q)
  let : SimplyConnectedSpace U := eU.symm.toHomotopyEquiv.simplyConnectedSpace
  let : SimplyConnectedSpace V := eV.symm.toHomotopyEquiv.simplyConnectedSpace
  exact simplyConnectedSpace_of_cover_sphereOverlap hU hV hUV e

/-- Actual restriction followed by puncture extension gives the integral H² direct sum. -/
@[expose] def integralH2PuncturedCoverEquiv
    (p : M) (q : N) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (eU : ↥({p}ᶜ : Set M) ≃ₜ U) (eV : ↥({q}ᶜ : Set N) ≃ₜ V)
    (e : ↥(U ∩ V) ≃ₕ Metric.sphere (0 : Model4) 1) :
    IntegralH2 X ≃ₗ[ℤ] (IntegralH2 M × IntegralH2 N) := by
  have hd : 2 < Module.rank ℝ Model4 := by
    rw [← Module.finrank_eq_rank]
    norm_num [Model4]
  let : SimplyConnectedSpace ↥({p}ᶜ : Set M) :=
    isSimplyConnected_compl_finite hd (Set.finite_singleton p)
  let : SimplyConnectedSpace ↥({q}ᶜ : Set N) :=
    isSimplyConnected_compl_finite hd (Set.finite_singleton q)
  let : SimplyConnectedSpace U := eU.symm.toHomotopyEquiv.simplyConnectedSpace
  let : SimplyConnectedSpace V := eV.symm.toHomotopyEquiv.simplyConnectedSpace
  let EM := (integralCohomologyHomeomorphEquiv 2 eU).trans
    (integralH2ComplementFiniteEquiv (Set.finite_singleton p)).symm
  let EN := (integralCohomologyHomeomorphEquiv 2 eV).trans
    (integralH2ComplementFiniteEquiv (Set.finite_singleton q)).symm
  exact (integralH2SphereOverlapEquiv hU hV hUV e).trans
    (EM.toAddEquiv.prodCongr EN.toAddEquiv).toIntLinearEquiv

/-- The first output is determined by equality of the original pullbacks on the punctured piece. -/
@[simp]
theorem integralH2PuncturedCoverEquiv_left
    (p : M) (q : N) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (eU : ↥({p}ᶜ : Set M) ≃ₜ U) (eV : ↥({q}ᶜ : Set N) ≃ₜ V)
    (e : ↥(U ∩ V) ≃ₕ Metric.sphere (0 : Model4) 1) (a : IntegralH2 X) :
    integralSingularCohomologyMap 2 (singularSubspaceInclusion ({p}ᶜ : Set M))
        (integralH2PuncturedCoverEquiv p q hU hV hUV eU eV e a).1 =
      integralSingularCohomologyMap 2
        ((ContinuousMap.subtypeVal U).comp ⟨eU, eU.continuous⟩) a := by
  change integralH2ComplementFiniteEquiv (Set.finite_singleton p)
    ((integralH2ComplementFiniteEquiv (Set.finite_singleton p)).symm
      (integralCohomologyHomeomorphEquiv 2 eU
        (integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal U) a))) = _
  rw [LinearEquiv.apply_symm_apply, integralCohomologyHomeomorphEquiv_apply,
    integralSingularCohomologyMap_comp]
  rfl

/-- The second output is determined by equality of the original pullbacks on the punctured piece. -/
@[simp]
theorem integralH2PuncturedCoverEquiv_right
    (p : M) (q : N) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (eU : ↥({p}ᶜ : Set M) ≃ₜ U) (eV : ↥({q}ᶜ : Set N) ≃ₜ V)
    (e : ↥(U ∩ V) ≃ₕ Metric.sphere (0 : Model4) 1) (a : IntegralH2 X) :
    integralSingularCohomologyMap 2 (singularSubspaceInclusion ({q}ᶜ : Set N))
        (integralH2PuncturedCoverEquiv p q hU hV hUV eU eV e a).2 =
      integralSingularCohomologyMap 2
        ((ContinuousMap.subtypeVal V).comp ⟨eV, eV.continuous⟩) a := by
  change integralH2ComplementFiniteEquiv (Set.finite_singleton q)
    ((integralH2ComplementFiniteEquiv (Set.finite_singleton q)).symm
      (integralCohomologyHomeomorphEquiv 2 eV
        (integralSingularCohomologyMap 2 (ContinuousMap.subtypeVal V) a))) = _
  rw [LinearEquiv.apply_symm_apply, integralCohomologyHomeomorphEquiv_apply,
    integralSingularCohomologyMap_comp]
  rfl

end Smoothability
