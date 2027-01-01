/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.Orthogonality
public import Smoothability.ConnectedSum.Collapse
public import Smoothability.Topology.CohomologyProduct

/-! # Collapse pullbacks identify the actual diagonal intersection blocks -/

public section
noncomputable section

open Set Topology ContinuousMap DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  (f : C(Model4, M)) (hf : IsOpenEmbedding f) (g : C(Model4, N)) (hg : IsOpenEmbedding g)

/-- A collapse satisfying the two geometric homotopies pulls back to the first
actual H² summand. -/
theorem integralH2Equiv_pullback_pinchLeft (P : C(ChartConnectedSum f hf g hg, M))
    (hl : Homotopic (P.comp (left f hf g hg)) (ContinuousMap.subtypeVal _))
    (hr : Homotopic (P.comp (right f hf g hg)) (ContinuousMap.const _ (f 0)))
    (a : IntegralH2 M) :
    integralH2Equiv f hf g hg (integralSingularCohomologyMap 2 P a) = (a, 0) := by
  apply Prod.ext
  · apply (integralH2ComplementFiniteEquiv (finite_singleton (f 0))).injective
    change integralSingularCohomologyMap 2 (singularSubspaceInclusion ({f 0}ᶜ : Set M)) _ = _
    rw [integralH2Equiv_left]
    have h := LinearMap.congr_fun (integralSingularCohomologyMap_eq_of_homotopic hl 2) a
    rw [integralSingularCohomologyMap_comp] at h
    exact h
  · apply (integralH2ComplementFiniteEquiv (finite_singleton (g 0))).injective
    change integralSingularCohomologyMap 2 (singularSubspaceInclusion ({g 0}ᶜ : Set N)) _ = _
    rw [integralH2Equiv_right]
    have h := LinearMap.congr_fun (integralSingularCohomologyMap_eq_of_homotopic hr 2) a
    rw [integralSingularCohomologyMap_comp,
      integralSingularCohomologyMap_const 2 (by decide)] at h
    exact h.trans (map_zero _).symm

/-- The symmetric collapse pulls back to the second actual H² summand. -/
theorem integralH2Equiv_pullback_pinchRight (P : C(ChartConnectedSum f hf g hg, N))
    (hl : Homotopic (P.comp (left f hf g hg)) (ContinuousMap.const _ (g 0)))
    (hr : Homotopic (P.comp (right f hf g hg)) (ContinuousMap.subtypeVal _))
    (b : IntegralH2 N) :
    integralH2Equiv f hf g hg (integralSingularCohomologyMap 2 P b) = (0, b) := by
  apply Prod.ext
  · apply (integralH2ComplementFiniteEquiv (finite_singleton (f 0))).injective
    change integralSingularCohomologyMap 2 (singularSubspaceInclusion ({f 0}ᶜ : Set M)) _ = _
    rw [integralH2Equiv_left]
    have h := LinearMap.congr_fun (integralSingularCohomologyMap_eq_of_homotopic hl 2) b
    rw [integralSingularCohomologyMap_comp,
      integralSingularCohomologyMap_const 2 (by decide)] at h
    exact h.trans (map_zero _).symm
  · apply (integralH2ComplementFiniteEquiv (finite_singleton (g 0))).injective
    change integralSingularCohomologyMap 2 (singularSubspaceInclusion ({g 0}ᶜ : Set N)) _ = _
    rw [integralH2Equiv_right]
    have h := LinearMap.congr_fun (integralSingularCohomologyMap_eq_of_homotopic hr 2) b
    rw [integralSingularCohomologyMap_comp] at h
    exact h

/-- The first diagonal block is the original input pairing evaluated on the actual
pushforward of the degree-four class by the collapse. -/
theorem intersectionForm_pinchLeft (P : C(ChartConnectedSum f hf g hg, M))
    (hl : Homotopic (P.comp (left f hf g hg)) (ContinuousMap.subtypeVal _))
    (hr : Homotopic (P.comp (right f hf g hg)) (ContinuousMap.const _ (f 0)))
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg)) (a b : IntegralH2 M) :
    intersectionForm u ((integralH2Equiv f hf g hg).symm (a, 0))
        ((integralH2Equiv f hf g hg).symm (b, 0)) =
      intersectionForm (integralSingularHomologyMap 4 P u) a b := by
  have hp (c : IntegralH2 M) : (integralH2Equiv f hf g hg).symm (c, 0) =
      integralSingularCohomologyMap 2 P c := by
    apply (integralH2Equiv f hf g hg).injective
    rw [LinearEquiv.apply_symm_apply, integralH2Equiv_pullback_pinchLeft f hf g hg P hl hr]
  rw [hp, hp]
  exact intersectionForm_natural P u a b

/-- The second diagonal block has the symmetric pushforward formula. -/
theorem intersectionForm_pinchRight (P : C(ChartConnectedSum f hf g hg, N))
    (hl : Homotopic (P.comp (left f hf g hg)) (ContinuousMap.const _ (g 0)))
    (hr : Homotopic (P.comp (right f hf g hg)) (ContinuousMap.subtypeVal _))
    (u : integralSingularHomology 4 (ChartConnectedSum f hf g hg)) (a b : IntegralH2 N) :
    intersectionForm u ((integralH2Equiv f hf g hg).symm (0, a))
        ((integralH2Equiv f hf g hg).symm (0, b)) =
      intersectionForm (integralSingularHomologyMap 4 P u) a b := by
  have hp (c : IntegralH2 N) : (integralH2Equiv f hf g hg).symm (0, c) =
      integralSingularCohomologyMap 2 P c := by
    apply (integralH2Equiv f hf g hg).injective
    rw [LinearEquiv.apply_symm_apply, integralH2Equiv_pullback_pinchRight f hf g hg P hl hr]
  rw [hp, hp]
  exact intersectionForm_natural P u a b

end Smoothability.ChartConnectedSum
