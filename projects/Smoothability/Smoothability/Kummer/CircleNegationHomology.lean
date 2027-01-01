/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusHomology
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import Mathlib.Analysis.Complex.OperatorNorm
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.Analysis.Complex.Circle

/-! # The actual negation action on the period circle's homology -/

public section
noncomputable section

open CategoryTheory AlgebraicTopology Metric

namespace Smoothability.Kummer

/-- The complex unit sphere model, retaining the original period-circle parametrization. -/
@[expose] def periodCircleComplexSphereHomeomorph : PeriodCircle ≃ₜ sphere (0 : ℂ) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans Circle.homeomorphSphere

@[simp]
theorem periodCircleComplexSphereHomeomorph_val (x : PeriodCircle) :
    (periodCircleComplexSphereHomeomorph x : ℂ) = AddCircle.toCircle x := by
  simp only [periodCircleComplexSphereHomeomorph, Homeomorph.trans_apply,
    Circle.coe_homeomorphSphere_apply, AddCircle.homeomorphCircle_apply]

/-- Conjugation restricted to the actual complex unit sphere. -/
@[expose] def complexSphereConjugation : C(sphere (0 : ℂ) 1, sphere (0 : ℂ) 1) :=
  ⟨Complex.conjLIE.toLinearIsometry.unitSphereMap,
    Complex.conjLIE.toLinearIsometry.continuous_unitSphereMap⟩

/-- Negation of the original angular coordinate is complex conjugation, not the antipodal map. -/
theorem periodCircleComplexSphereHomeomorph_neg (x : PeriodCircle) :
    periodCircleComplexSphereHomeomorph (-x) =
      complexSphereConjugation (periodCircleComplexSphereHomeomorph x) := by
  apply Subtype.ext
  change (periodCircleComplexSphereHomeomorph (-x) : ℂ) =
    (Complex.conjLIE.toLinearIsometry.unitSphereMap
      (periodCircleComplexSphereHomeomorph x) : ℂ)
  rw [LinearIsometry.coe_unitSphereMap_apply]
  change (periodCircleComplexSphereHomeomorph (-x) : ℂ) =
    starRingEnd ℂ (periodCircleComplexSphereHomeomorph x : ℂ)
  rw [periodCircleComplexSphereHomeomorph_val, periodCircleComplexSphereHomeomorph_val,
    AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

variable (k : Type) [CommRing k]

/-- The degree-one conjugation action follows from its real determinant, equal to minus one. -/
theorem complexSphereConjugation_homologyOne :
    ((singularHomologyFunctor.{0} (ModuleCat.{0} k) 1).obj (ModuleCat.of k k)).map
      (TopCat.ofHom complexSphereConjugation) = -𝟙 _ := by
  let R := ModuleCat.of k k
  have hred := TauCeti.reducedSingularHomologyFunctor_map_unitSphereMap R
    (n := 1) Complex.finrank_real_complex Complex.conjLIE.toLinearIsometry
  have hred' : (TauCeti.reducedSingularHomologyFunctor R 1).map
      (TopCat.ofHom complexSphereConjugation) = -𝟙 _ := by
    have hd : LinearMap.det Complex.conjLIE.toLinearIsometry.toLinearMap = -1 :=
      Complex.det_conjLIE
    rw [hd] at hred
    norm_num at hred
    exact hred
  let e := TauCeti.reducedSingularHomologySuccIso R 0
  apply (cancel_epi ((e.app (TopCat.of (sphere (0 : ℂ) 1))).hom)).mp
  have h := e.hom.naturality (TopCat.ofHom complexSphereConjugation)
  change (TauCeti.reducedSingularHomologyFunctor R 1).map
    (TopCat.ofHom complexSphereConjugation) ≫ _ = _ at h
  rw [hred', Preadditive.neg_comp, Category.id_comp] at h
  rw [Preadditive.comp_neg, Category.comp_id]
  convert h.symm using 1 <;> rfl

/-- In every degree the circle's conjugation action is multiplication by the parity sign. -/
theorem complexSphereConjugation_homology (n : ℕ) :
    ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
      (TopCat.ofHom complexSphereConjugation) = ((-1 : ℤ) ^ n) • 𝟙 _ := by
  cases n with
  | zero =>
      let : PathConnectedSpace (sphere (0 : ℂ) 1) :=
        periodCircleComplexSphereHomeomorph.pathConnectedSpace
      rw [pow_zero, one_smul]
      apply (cancel_mono ((TopCat.of (sphere (0 : ℂ) 1)).singularHomology₀ε
        (ModuleCat.of k k))).mp
      simp only [TauCeti.singularHomologyMap_singularHomology₀ε, Category.id_comp]
  | succ n =>
      cases n with
      | zero =>
          simpa only [Nat.zero_add, pow_one, neg_one_zsmul] using
            complexSphereConjugation_homologyOne k
      | succ n =>
          have h := TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne
            (ModuleCat.of k k) (by exact Complex.finrank_real_complex : Module.finrank ℝ ℂ = 1 + 1)
            (by omega : n + 1 + 1 ≠ 1)
          have hz := h.of_iso
            ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of k k) (n + 1)).app
              (TopCat.of (sphere (0 : ℂ) 1))).symm
          exact hz.eq_of_src _ _

/-- The original angular negation acts by the parity sign on its actual singular homology. -/
theorem periodCircle_neg_homology (n : ℕ) :
    ((singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)).map
      (TopCat.ofHom ⟨fun x : PeriodCircle => -x, continuous_neg⟩) =
        ((-1 : ℤ) ^ n) • 𝟙 _ := by
  let F := (singularHomologyFunctor.{0} (ModuleCat.{0} k) n).obj (ModuleCat.of k k)
  let e : TopCat.of PeriodCircle ≅ TopCat.of (sphere (0 : ℂ) 1) :=
    TopCat.isoOfHomeo periodCircleComplexSphereHomeomorph
  apply (cancel_mono (F.map e.hom)).mp
  have he : (TopCat.ofHom ⟨fun x : PeriodCircle => -x, continuous_neg⟩) ≫ e.hom =
      e.hom ≫ TopCat.ofHom complexSphereConjugation := by
    ext x : 1
    exact periodCircleComplexSphereHomeomorph_neg x
  rw [← F.map_comp, he, F.map_comp, complexSphereConjugation_homology,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

end Smoothability.Kummer
