/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the exceptional prime and its local equation.
-/
import CrossingParameters
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdiffbasis
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # Integral closure at an exceptional prime

The local equation at a closed point generates the prime in that
stalk. After passing to the generic point of the divisor it generates
the maximal ideal. The local criterion for a principal ideal domain
then supplies integral closure.
-/

open AlgebraicGeometry IsLocalRing Set
open private gen_fraction from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdiffbasis

namespace MMPCheck.Projective

variable {M : Scheme.{0}}

private theorem principal_at_generization {x y : M} (h : y ⤳ x) (t : M.presheaf.stalk x)
    (he : Ideal.comap (M.presheaf.stalkSpecializes h).hom
      (maximalIdeal (M.presheaf.stalk y)) = Ideal.span {t}) :
    (maximalIdeal (M.presheaf.stalk y)).IsPrincipal := by
  let φ := (M.presheaf.stalkSpecializes h).hom
  let m := maximalIdeal (M.presheaf.stalk y)
  refine ⟨⟨φ t, le_antisymm ?_ ?_⟩⟩
  · intro u hu
    obtain ⟨a, b, hb, hab⟩ := gen_fraction h u
    have ha : a ∈ Ideal.comap φ m := by
      change M.presheaf.stalkSpecializes h a ∈ m
      rw [← hab]
      exact m.mul_mem_right _ hu
    rw [show Ideal.comap φ m = Ideal.span {t} from he, Ideal.mem_span_singleton] at ha
    apply (Ideal.mul_unit_mem_iff_mem _ hb).mp
    rw [hab, Ideal.mem_span_singleton]
    exact map_dvd φ ha
  rw [Ideal.span_le, singleton_subset_iff]
  change t ∈ Ideal.comap φ m
  rw [show Ideal.comap φ m = Ideal.span {t} from he]
  exact Ideal.subset_span (mem_singleton _)

/-- A single incident local parameter at a closed point suffices for
integral closure of the stalk at the generic point of that component. -/
theorem exceptional_normal [IsIntegral M] [IsLocallyNoetherian M] [JacobsonSpace M]
    {δ : Type*} {z : δ → M} {n : ℕ} (h : CrossingParameters z n) (i : δ) :
    IsIntegrallyClosed (M.presheaf.stalk (z i)) := by
  obtain ⟨x, hx, hclosed⟩ := nonempty_inter_closedPoints
    ((singleton_nonempty (z i)).mono subset_closure) isClosed_closure.isLocallyClosed
  have hi : z i ⤳ x := specializes_iff_mem_closure.mpr hx
  obtain ⟨_, _, _, _, he⟩ := h x hclosed
  have hp := principal_at_generization hi _ (he i hi)
  have : IsPrincipalIdealRing (M.presheaf.stalk (z i)) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (M.presheaf.stalk (z i))).out 5 1).mp hp
  infer_instance

end MMPCheck.Projective
