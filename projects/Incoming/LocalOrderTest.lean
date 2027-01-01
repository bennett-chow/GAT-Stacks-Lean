/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the two local formulations of klt.
-/
import LocalPullback
import CycleCriterion
import WedgeOrder

/-! # Orders on the fixed resolution without a chosen cover

Use the order of the rational form at each prime and extend by zero.
The test at an exceptional prime uses just one equation at its center.
The coefficient it computes is independent of this choice.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace MMPCheck.Projective

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
  [IsLocallyNoetherian M] [IsLocallyNoetherian X]
  {δ : Type*} [Fintype δ] {z : δ → M} {m n : ℕ} {p : M ⟶ X}

open Classical in
/-- The multiplicities of the indicated multiple of the canonical divisor
as a function on scheme points. -/
def multipleOrders [Algebra ℂ X.functionField] (ℓ : ℕ)
    (Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField))
    (x : X) : ℤ :=
  if Order.coheight x = 1 then
    (ℓ : ℤ) * frameOrder (RingEquiv.refl X.functionField) Q x else 0

/-- The function of multiplicities is independent of the basis used
to represent the given top form. -/
theorem multiple_orders_of_wedge [Algebra ℂ X.functionField] (ℓ : ℕ)
    (Q R : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField))
    (hw : exteriorPower.ιMulti X.functionField n Q = exteriorPower.ιMulti X.functionField n R) :
    multipleOrders ℓ Q = multipleOrders ℓ R := by
  funext x
  unfold multipleOrders
  rw [frame_order_of_wedge (RingEquiv.refl X.functionField) Q R hw]

/-- The prime order function with its zero extension is the entire
coefficient function of the given multiple. -/
theorem multiple_orders_eq (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (ℓ : ℕ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField),
    ∀ D : AlgebraicCycle X ℤ,
    IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q D →
    (fun y => (ℓ : ℤ) * D y) = multipleOrders ℓ Q := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q D hD
  funext y
  by_cases hy : Order.coheight y = 1
  · simp only [multipleOrders, ite_eq_left hy, frame_at_prime hD y hy (hn y)]
  simp only [multipleOrders, ite_eq_right hy, weil_off_prime hD.1 hy, mul_zero]

variable [CompactSpace M] [CompactSpace X]

/-- A local equation at every point and one strict inequality at each
exceptional prime are equivalent to the discrepancy equation with the
strict bounds for a common rational top form. -/
theorem local_order_test (s : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s]
    [LocallyOfFiniteType (p ≫ s)] (res : ResolutionCoordinates p z m)
    (hz : ∀ i, Order.coheight (z i) = 1) (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField),
    let v := multipleOrders ℓ Q
    ((∀ x : X, ∃ d, LocalEquation v x d) ∧
      (∀ i, ∃ d, LocalEquation v (p (z i)) d ∧
        -1 < (frameOrder e Q (z i) : ℝ) - (Scheme.ord (e d) (z i) : ℝ) / ℓ)) ↔
    ∃ (KX : AlgebraicCycle X ℤ) (KM P : AlgebraicCycle M ℤ) (α : δ → ℝ),
      IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX ∧
      IsCanonicalDivisorOf (p ≫ s) e (field_pullback_constants p s e he) Q KM ∧
      (∀ x : X, ∃ d, LocalEquation (fun y => (ℓ : ℤ) * KX y) x d) ∧
      PullbackOrders p e (fun y => (ℓ : ℤ) * KX y) P ∧
      (∀ i, -1 < α i) ∧
      ∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ i, Set.indicator {z i} (fun _ => α i) y := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q v
  constructor
  · rintro ⟨hl, hk⟩
    obtain ⟨P, hp, _⟩ := local_pullback p e he hn v hl
    obtain ⟨U, d, hu, hd, ho⟩ := local_equation_cover v hl
    have cover (x : X) : ∃ j, x ∈ U j := ⟨x, hu x⟩
    have ht := principal_units hn U d hd v ho
    have hc (j) (x : X) (h : x ∈ U j) (hx : Order.coheight x = 1) :
        Scheme.ord (d j) x = (ℓ : ℤ) * frameOrder (RingEquiv.refl X.functionField) Q x := by
      rw [ho j x h hx]
      exact ite_eq_left hx
    have hP (j) (y : M) (h : p y ∈ U j) : P y = Scheme.ord (e (d j)) y :=
      hp.2 y _ ⟨hd j, U j, h, ho j⟩
    have hk' (i) : ∃ j, p (z i) ∈ U j ∧
        -1 < (frameOrder e Q (z i) : ℝ) - (Scheme.ord (e (d j)) (z i) : ℝ) / ℓ := by
      obtain ⟨f, hf, hi⟩ := hk i
      refine ⟨p (z i), hu _, ?_⟩
      rwa [← hP _ _ (hu _), hp.2 _ _ hf]
    obtain ⟨KX, KM, α, hX, hM, _, ha, _, hdsc⟩ :=
      prime_canonical_cycles s res hz hn e he U d cover hd ht ℓ hℓ Q hc hk'
    have hpb := cartier_pullback_cycle p e he U d cover hd ht
    rw [hpb.unique hpb.exists.choose_spec ⟨hp.1, hP⟩] at hdsc
    refine ⟨KX, KM, P, α, hX, hM, ?_, ?_, ha, hdsc⟩
    · rwa [multiple_orders_eq s hn ℓ Q KX hX]
    rwa [multiple_orders_eq s hn ℓ Q KX hX]
  rintro ⟨KX, KM, P, α, hX, hM, hl, hp, ha, hdsc⟩
  rw [multiple_orders_eq s hn ℓ Q KX hX] at hl hp
  refine ⟨hl, fun i => ?_⟩
  obtain ⟨d, hd⟩ := hl (p (z i))
  refine ⟨d, hd, ?_⟩
  have hi := ha i
  rwa [exceptional_coefficient res.distinct hdsc i, frame_at_exceptional hM res.parameters i (hz i),
    hp.2 _ _ hd] at hi

end MMPCheck.Projective
end
