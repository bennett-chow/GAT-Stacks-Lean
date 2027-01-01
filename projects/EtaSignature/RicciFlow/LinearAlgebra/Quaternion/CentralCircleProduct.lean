/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.LinearAlgebra.Quaternion.CircleProductAction
import RicciFlow.LinearAlgebra.Quaternion.CyclicRepExpansion
import RicciFlow.GroupTheory.Quotient.CentralCyclic
import RicciFlow.LinearAlgebra.Orthogonal.QuotientAction

/-! # IndexTheory.SphericalCotangentDefect -/

namespace IndexTheory.SphericalCotangentDefect

open ZMod.OddDouble CentralCyclicQuotient
open scoped Quaternion

/-- The actual even cyclic product action factors through the exact central quotient map. -/
theorem circleProductAction_centralMap {G : Type*} [Group G] (m : ℕ) [NeZero m] (hm : Odd m)
    (z : G) (hz : z ^ 2 = 1) (hc : ∀ g : G, Commute z g)
    (π : G →* unitary ℍ) (hπz : (π z : ℍ) = -1) :
    circleProductAction (2 * m) π =
      (circleProductAction m π).comp (centralMap m hm z hz hc) := by
  apply MonoidHom.ext
  rintro ⟨t,g⟩
  apply LinearIsometryEquiv.ext
  intro x
  change circleProductAction (2 * m) π (t,g) x =
    circleProductAction m π
      (Multiplicative.ofAdd (halfResidue m hm t.toAdd), z ^ (parity m t.toAdd).val * g) x
  rw [circleProductAction_apply, circleProductAction_apply]
  congr 1
  rw [map_mul, map_pow]
  change (cyclicRep (2 * m) t : ℍ) * Quaternion.linearIsometryEquivTuple.symm x *
      star (π g : ℍ) =
    (cyclicRep m (Multiplicative.ofAdd (halfResidue m hm t.toAdd)) : ℍ) *
      Quaternion.linearIsometryEquivTuple.symm x *
        star ((π z : ℍ) ^ (parity m t.toAdd).val * (π g : ℍ))
  have hleft : (cyclicRep (2 * m) t : ℍ) =
      (-1 : ℍ) ^ (parity m t.toAdd).val *
        (cyclicRep m (Multiplicative.ofAdd (halfResidue m hm t.toAdd)) : ℍ) :=
    cyclicRep_decomposition m hm t.toAdd
  rw [hleft, hπz]
  generalize he : parity m t.toAdd = e
  fin_cases e
  · change ((-1 : ℍ) ^ 0 * _) * _ * star _ = _ * _ * star ((-1 : ℍ) ^ 0 * _)
    simp
  · change ((-1 : ℍ) ^ 1 * _) * _ * star _ = _ * _ * star ((-1 : ℍ) ^ 1 * _)
    simp

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1

variable {G : Type*} [Group G] (m : ℕ) [NeZero m] (hm : Odd m)
  (z : G) (hz : z ^ 2 = 1) (hc : ∀ g : G, Commute z g)
  (π : G →* unitary ℍ) (hπz : (π z : ℍ) = -1)

local notation "C" => (Multiplicative (ZMod (2 * m)) × G) ⧸
  MonoidHom.ker (centralMap m hm z hz hc)

include hπz

/-- The exact finite algebraic kernel acts trivially in the original real representation. -/
theorem centralMap_ker_le_circleProduct_ker :
    (centralMap m hm z hz hc).ker ≤ (circleProductAction (2 * m) π).ker := by
  intro g hg
  rw [circleProductAction_centralMap m hm z hz hc π hπz]
  change circleProductAction m π (centralMap m hm z hz hc g) = 1
  rw [show centralMap m hm z hz hc g = 1 from hg, map_one]

/-- The actual even cyclic product action descended through its explicit central kernel. -/
noncomputable def centralCircleProductAction : C →* (E4 ≃ₗᵢ[ℝ] E4) :=
  QuotientGroup.lift (centralMap m hm z hz hc).ker (circleProductAction (2 * m) π)
    (centralMap_ker_le_circleProduct_ker m hm z hz hc π hπz)

/-- The canonical quotient action has the same matrices as the accepted odd product,
reindexed by the explicit computable quotient equivalence. -/
theorem centralCircleProductAction_eq_comp :
    centralCircleProductAction m hm z hz hc π hπz =
      (circleProductAction m π).comp (quotientEquiv m hm z hz hc).toMonoidHom := by
  apply MonoidHom.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    change circleProductAction (2 * m) π g = circleProductAction m π (centralMap m hm z hz hc g)
    exact congrArg (fun f => f g) (circleProductAction_centralMap m hm z hz hc π hπz)

/-- The descended representation preserves the original positive orientation. -/
theorem det_centralCircleProductAction (g : C) :
    LinearMap.det (centralCircleProductAction m hm z hz hc π hπz g).toLinearEquiv.toLinearMap =
      1 :=
  RicciFlow.OrthogonalAction.det_quotient_lift _ _ _ (det_circleProductAction (2 * m) π) g

/-- The actual central quotient action is free, with all freeness supplied internally
by the faithful right representation and coprime odd factor. -/
theorem centralCircleProductAction_free [Fintype G] (hπ : Function.Injective π)
    (hcop : m.Coprime (Fintype.card G)) (g : C) (x : S3)
    (hfix : centralCircleProductAction m hm z hz hc π hπz g (x : E4) = x) : g = 1 := by
  rw [centralCircleProductAction_eq_comp] at hfix
  have he := circleProductAction_free m π hπ hcop (quotientEquiv m hm z hz hc g) x hfix
  apply (quotientEquiv m hm z hz hc).injective
  simpa only [map_one] using he

/-- The actual raw representation kernel is exactly the two-point algebraic kernel. -/
theorem circleProductAction_central_kernel [Fintype G] (hπ : Function.Injective π)
    (hcop : m.Coprime (Fintype.card G)) :
    (circleProductAction (2 * m) π).ker = (centralMap m hm z hz hc).ker := by
  rw [circleProductAction_centralMap m hm z hz hc π hπz]
  exact MonoidHom.ker_comp_of_injective _ _
    (RicciFlow.OrthogonalAction.injective_of_free _ (circleProductAction_free m π hπ hcop))

include hm hz hc in
/-- The original even-product image is exactly the actual odd-product image,
through the explicit central quotient map and its section. -/
theorem circleProductAction_central_range :
    (circleProductAction (2 * m) π).range = (circleProductAction m π).range := by
  ext A
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨centralMap m hm z hz hc g, ?_⟩
    exact (congrArg (fun f => f g) (circleProductAction_centralMap m hm z hz hc π hπz)).symm
  · rintro ⟨g, rfl⟩
    refine ⟨sectionMap m g, ?_⟩
    rw [circleProductAction_centralMap m hm z hz hc π hπz]
    change circleProductAction m π (centralMap m hm z hz hc (sectionMap m g)) = _
    rw [section_rightInverse m hm z hz hc]

include hm hz hc in
/-- The original noncoprime product has an effective matrix image of the asserted order. -/
theorem card_range_circleProductAction_central [Fintype G] (hπ : Function.Injective π)
    (hcop : m.Coprime (Fintype.card G)) :
    Nat.card (circleProductAction (2 * m) π).range = m * Fintype.card G := by
  rw [circleProductAction_central_range m hm z hz hc π hπz]
  change Nat.card (Set.range (circleProductAction m π)) = _
  rw [Nat.card_range_of_injective
    (RicciFlow.OrthogonalAction.injective_of_free _ (circleProductAction_free m π hπ hcop))]
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card]

end IndexTheory.SphericalCotangentDefect
