/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted comparison of the fixed canonical divisors and incoming frame.
-/
import CanonicalSubcover

/-! # The two prime order tests for one prescribed rational form

The canonical divisors of the form and its pullback supply local generators
of the two top differential images. Identify those images with the spans of
the minors and use the Cartier equation at the center of each prime on M.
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

/-- Restrict the Cartier equations and weights along one choice of centers.
For the fixed rational frame Q, the orders are those of the inverse local
generators in the two given canonical divisors. -/
theorem fixed_subcover
    (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)] (p : M ⟶ X)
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
        let A := X.presheaf.stalk x
        let δx := fun u : Fin m → A => Q.det fun j => KaehlerDifferential.D ℂ X.functionField
          (algebraMap A X.functionField (u j))
        ∃ g : X.functionField, g ≠ 0 ∧
          Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
          (ℓ : ℝ) * Scheme.ord g⁻¹ x = (Scheme.ord ((d ∘ c) x) x : ℝ)) ∧
      ∀ y : M, Order.coheight y = 1 →
        let A := M.presheaf.stalk y
        let δy := fun u : Fin m → A => e (Q.det fun j => KaehlerDifferential.D ℂ X.functionField
          (e.symm (algebraMap A M.functionField (u j))))
        ∃ g : M.functionField, g ≠ 0 ∧
          Submodule.span A (Set.range δy) = Submodule.span A {g} ∧
          (ℓ : ℝ) * Scheme.ord g⁻¹ y =
            (Scheme.ord (e ((d ∘ c) (p y))) y : ℝ) +
              ℓ * ∑ j, Set.indicator {z j} (fun _ => α j) y := by
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection s)).toAlgebra
  intro Q hX hM
  obtain ⟨c, hcov, hunit⟩ := cartier_centers U d cover hd ht
  obtain ⟨W, a, hW, weights⟩ := klt_weights_of_smooth_germs s i hi l hl hw
    (U ∘ c) (fun x => (hcov x).1)
  refine ⟨c, W, a, hW, weights (S ∘ c) ?_, fun j => (hcov j).2, ?_, ?_, ?_⟩
  · exact fun j y hy => hS (c j) y hy
  · exact fun j x hx => hunit (c j) x ((hW j).2 hx)
  · intro x hx A δx
    obtain ⟨g, hg, gen, val⟩ := hX.2 x hx
    refine ⟨g, hg, ?_, ?_⟩
    · exact (top_differential_image s (RingEquiv.refl X.functionField)
        (fun _ => rfl) Q x).symm.trans gen
    rw [← val, Function.comp_apply, hc (c x) x (hcov x).1]
    simp
  intro y hy A δy
  obtain ⟨g, hg, gen, val⟩ := hM.2 y hy
  refine ⟨g, hg, ?_, ?_⟩
  · exact (top_differential_image (p ≫ s) e (field_pullback_constants p s e he) Q y).symm.trans gen
  have hp := (cartier_pullback_cycle p e he U d cover hd ht).exists.choose_spec
  have h := hdisc y
  rw [hp.2 (c (p y)) y (hcov _).1, val] at h
  have hpos : (ℓ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hℓ).ne'
  rw [h, mul_add, mul_div_cancel₀ _ hpos, Function.comp_apply]

end MMPCheck
end
