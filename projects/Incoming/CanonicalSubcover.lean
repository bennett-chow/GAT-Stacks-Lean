/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the canonical divisor and the adapted volume charts.
-/
import CanonicalCycles
import KltFrameWeights

/-! # A common choice of Cartier charts for both order tests and the weights

Select a chart at every scheme point of X, including the centers of primes
on the resolution. Restrict the equation and the squared frame norm along
the same selection. Shrink each open to a projective patch around its center.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck

open Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

variable {X M : Scheme.{0}} [IsIntegral X] [IsIntegral M]
    [IsLocallyNoetherian X] [IsLocallyNoetherian M] [CompactSpace M] {n : ℕ}

/-- The rational frame Q is kept on both models. The number m is its rank,
whereas n is the projective embedding dimension. The choices are independent
of time and of the metric of the supplied solution. -/
theorem canonical_subcover
    (s : X ⟶ Sℂ) [LocallyOfFiniteType s] [TopologicalSpace (OverPoint s)]
    (p : M ⟶ X) [LocallyOfFiniteType p]
    (Xn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (Mn : ∀ y : M, IsIntegrallyClosed (M.presheaf.stalk y))
    (e : X.functionField ≃+* M.functionField) (he : respects_stalks p e)
    (i : X ⟶ Proj (grading n)) (hi : i ≫ baseℂ n = s)
    (l : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        eval (l y).rep g = 0))
    (hw : RatioPatches (fun y => (l y).rep))
    {κ : Type*} (U : κ → X.Opens) (d : κ → X.functionField) (S : κ → (Sℂ ⟶ X) → ℝ)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (hd : ∀ j, d j ≠ 0)
    (ht : ∀ j k, ∀ x ∈ U j, x ∈ U k →
      ∃ u : X.presheaf.stalk x, IsUnit u ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField u * d k)
    (hS : ∀ j (y : OverPoint s), y.val (IsLocalRing.closedPoint ℂ) ∈ U j →
      0 < S j y.val ∧ AmbientSmoothGerm (fun t => (l t).rep) y (S j ∘ Subtype.val))
    (ℓ : ℕ) (hℓ : 0 < ℓ) (KX : AlgebraicCycle X ℤ) (KM : AlgebraicCycle M ℤ)
    (hc : ∀ j, ∀ x ∈ U j, Scheme.ord (d j) x = (ℓ : ℤ) * KX x)
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (hdisc : let P := (cartier_pullback_cycle p e he U d cover hd ht).exists.choose
      ∀ y : M, (KM y : ℝ) = (P y : ℝ) / ℓ + ∑ j, Set.indicator {z j} (fun _ => α j) y)
    (m : ℕ) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
    ∀ Q : Module.Basis (Fin m) X.functionField (KaehlerDifferential ℂ X.functionField),
    IsCanonicalDivisorOf s (RingEquiv.refl X.functionField) (fun _ => rfl) Q KX →
    IsCanonicalDivisorOf (p ≫ s) e (field_pullback_constants p s e he) Q KM →
    ∃ (c : X → κ) (W : X → X.Opens) (a : X → Fin (n + 1)),
      (∀ j, j ∈ W j ∧ W j ≤ U (c j)) ∧
      KltWeights s i W a (S ∘ c) ∧
      (∀ j, (d ∘ c) j ≠ 0) ∧
      (∀ j, ∀ x ∈ W j, ∃ u : X.presheaf.stalk x, IsUnit u ∧
        (d ∘ c) j = algebraMap (X.presheaf.stalk x) X.functionField u * (d ∘ c) x) ∧
      (∀ x : X, Order.coheight x = 1 →
        Scheme.ord ((d ∘ c) x) x = (ℓ : ℤ) * canonicalOrderAt x
          (fun u : Fin m → X.presheaf.stalk x => Q.det fun j =>
            KaehlerDifferential.D ℂ X.functionField
              (algebraMap (X.presheaf.stalk x) X.functionField (u j)))) ∧
      (∀ y : M, Order.coheight y = 1 →
        (canonicalOrderAt y (fun u : Fin m → M.presheaf.stalk y => e (Q.det fun j =>
          KaehlerDifferential.D ℂ X.functionField
            (e.symm (algebraMap (M.presheaf.stalk y) M.functionField (u j))))) : ℝ) -
          (Scheme.ord (e ((d ∘ c) (p y))) y : ℝ) / ℓ =
            ∑ j, Set.indicator {z j} (fun _ => α j) y) := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q hX hM
  obtain ⟨c, eqs⟩ := frame_equations_of_canonical_cycles s p Xn Mn e he U d cover hd ht
    ℓ hℓ KX KM hc z α hdisc m Q hX hM
  obtain ⟨hc₀, hunit, h₁, h₂⟩ := eqs Q
  simp only [Q.det_self, one_pow, one_mul] at hc₀ hunit h₁ h₂
  obtain ⟨W, a, hW, weights⟩ := klt_weights_of_smooth_germs s i hi l hl hw
    (U ∘ c) (fun x => (hc₀ x).1)
  refine ⟨c, W, a, hW, weights (S ∘ c) ?_, fun j => (hc₀ j).2, ?_, h₁, h₂⟩
  · exact fun j y hy => hS (c j) y hy
  exact fun j x hx => hunit j x ((hW j).2 hx)

end MMPCheck
end
