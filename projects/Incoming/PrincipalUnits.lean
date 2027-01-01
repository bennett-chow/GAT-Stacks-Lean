/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of local principality and Cartier equations.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltunit
import CartierPullback

/-! # Compatibility of local equations of a Weil divisor

At each point of an overlap the ratio has order zero at every
height-one prime of the local ring. Use normality at the center,
including when the center has higher codimension.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open DifferentialGeometry.PDE.RicciFlow
open private local_unit from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltunit
open private quotient_ord from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcartier

namespace MMPCheck.Projective

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]

/-- Local equations with the same prime orders differ by a unit in every
stalk of the intersection. -/
theorem principal_units (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {κ : Type*} (U : κ → X.Opens) (d : κ → X.functionField) (hd : ∀ j, d j ≠ 0)
    (v : X → ℤ) (hv : ∀ j, ∀ y ∈ U j, Order.coheight y = 1 → Scheme.ord (d j) y = v y) :
    ∀ j k, ∀ x ∈ U j, x ∈ U k → ∃ u : X.presheaf.stalk x, IsUnit u ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k := by
  intro j k x hj hk
  have ho (y : X) (hy : y ⤳ x) (hp : Order.coheight y = 1) :
      Scheme.ord (X := X) (d j / d k) y = 0 := by
    have he : (↑(1 : ℕ) : ℤ) * Scheme.ord (d j) y = Scheme.ord (d k) y := by
      rw [hv j y (hy.mem_open (U j).isOpen hj) hp, hv k y (hy.mem_open (U k).isOpen hk) hp]
      simp
    simpa only [pow_one] using quotient_ord (d j) (d k) (hd j) (hd k) y 1 he
  obtain ⟨u, hu, he⟩ := local_unit hn x _ (div_ne_zero (hd j) (hd k)) ho
  exact ⟨u, hu, by rw [he, div_mul_cancel₀ _ (hd k)]⟩

end MMPCheck.Projective
end
