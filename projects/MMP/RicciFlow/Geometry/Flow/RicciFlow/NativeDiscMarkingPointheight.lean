/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointjets
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Dimension at every closed point from one function field -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

open CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The dimension of the function field over its prescribed complex scalar map. -/
def nativeDiscPointHeight {M : Scheme.{0}} [IsIntegral M] (s : M ⟶ Sℂ) (d : ℕ) : Prop :=
  letI : Algebra ℂ M.functionField :=
    ((M.presheaf.germ ⊤ (genericPoint M) (by simp)).hom.comp (nativeDiscPointScalars s)).toAlgebra
  Algebra.trdeg ℂ M.functionField = ↑d

/-- Closed-point dimensions and transfer along the given birational pullback. -/
def nativeDiscMarkingPointheightContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] (s : M ⟶ Sℂ) [LocallyOfFiniteType s] (d : ℕ),
    nativeDiscPointHeight s d →
    (∀ x : M, IsClosed {x} → ringKrullDim (M.presheaf.stalk x) = d) ∧
    ∀ {X : Scheme.{0}} [IsIntegral X] (p : M ⟶ X) (r : X ⟶ Sℂ), p ≫ r = s →
      ∀ e : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p x),
        e (algebraMap (X.presheaf.stalk (p x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p.stalkMap x a)) →
      nativeDiscPointHeight r d

open MvPolynomial

private lemma polynomial_height {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : P.IsMaximal) : (n : ℕ∞) ≤ P.height := by
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal ℂ hp
  let f (k : ℕ) : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    eval₂Hom C fun i => if i.val < k then C (x i) else X i
  have h (k : ℕ) (hk : k ≤ n) : (k : ℕ∞) ≤ (RingHom.ker (f k)).height := by
    induction k with
    | zero => simp
    | succ k ih =>
      have he : (f (k + 1)).comp (f k) = f (k + 1) := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [f]
        intro i
        by_cases hi : i.val < k
        · simp [f, hi, Nat.not_lt.mpr hi.le]
        simp [f, hi]
      have hlt : RingHom.ker (f k) < RingHom.ker (f (k + 1)) := by
        refine lt_of_le_not_ge (fun p h => ?_) ?_
        · rw [RingHom.mem_ker] at h ⊢
          rw [← he, RingHom.comp_apply, h, _root_.map_zero]
        intro h
        let i : Fin n := ⟨k, hk⟩
        have hq : X i - C (x i) ∈ RingHom.ker (f (k + 1)) := by simp [f, i]
        have hh := RingHom.mem_ker.mp (h hq)
        have ht : (X i : MvPolynomial (Fin n) ℂ) = C (x i) := by
          simpa [f, i, sub_eq_zero] using hh
        have hb := congrArg (pderiv i) ht
        simp at hb
      have := RingHom.ker_isPrime (f k)
      have := RingHom.ker_isPrime (f (k + 1))
      rw [Nat.cast_succ]
      exact (add_le_add (ih (by omega)) (le_refl 1)).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  refine (h n le_rfl).trans (Ideal.height_mono ?_)
  have he : (eval x).comp (f n) = eval x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f]
    intro i
    simp [f]
  intro p hp
  rw [hx, mem_vanishingIdeal_singleton_iff]
  change eval x p = 0
  rw [← he, RingHom.comp_apply, RingHom.mem_ker.mp hp, _root_.map_zero]

private lemma norm_height {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Algebra ℂ A] [Algebra.FiniteType ℂ A] (d : ℕ) (hd : Algebra.trdeg ℂ A = ↑d)
    (Q : Ideal A) [Q.IsMaximal] : Q.height = d := by
  obtain ⟨k, f, hi, hint⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let P := MvPolynomial (Fin k) ℂ
  let : Algebra P A := f.toRingHom.toAlgebra
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hi
  have : Algebra.IsIntegral P A := ⟨hint⟩
  have : IsScalarTower ℂ P A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have hk : k = d := by
    rw [← trdeg_add_eq ℂ P (A := A),
      trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic P A), add_zero] at hd
    simpa [P] using hd
  rw [← hk]
  apply le_antisymm
  · have hdim : ringKrullDim A ≤ ringKrullDim P :=
      Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap P A))
        (fun _ _ h => Ideal.IsIntegral.under_lt_under (R := P) h)
    have hp : ringKrullDim P = k := by
      unfold P
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      simp
    exact WithBot.coe_le_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans (hdim.trans_eq hp))
  have h := polynomial_height (Q.under P) inferInstance
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.under P) Q]
  exact h.trans le_self_add

private lemma function_height {M : Scheme.{0}} [IsIntegral M] (s : M ⟶ Sℂ)
    [LocallyOfFiniteType s] (d : ℕ) (hd : nativeDiscPointHeight s d)
    (x : M) (hx : IsClosed {x}) : ringKrullDim (M.presheaf.stalk x) = d := by
  obtain ⟨V, hv, hxV, _⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  let t : V := ⟨x, hxV⟩
  have : Nonempty V := ⟨t⟩
  have := LocallyOfFiniteType.isLocallyNoetherian s
  let b := nativeDiscPointScalars s
  let r := M.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
  let : Algebra ℂ Γ(M, V) := (r.hom.comp b).toAlgebra
  have : Algebra.FiniteType ℂ Γ(M, V) := by
    have hf := s.finiteType_appLE (isAffineOpen_top _) hv (by simp)
    have hg := RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).surjective
    have h : r.hom.comp b =
        (s.appLE ⊤ V (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom := by
      rfl
    change RingHom.FiniteType (r.hom.comp b)
    rw [h]
    exact hf.comp hg
  let : Algebra ℂ M.functionField :=
    ((M.presheaf.germ ⊤ (genericPoint M) (by simp)).hom.comp b).toAlgebra
  have : IsScalarTower ℂ Γ(M, V) M.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change M.presheaf.germ ⊤ (genericPoint M) _ (b a) =
      M.germToFunctionField V (r (b a))
    unfold Scheme.germToFunctionField r
    rw [M.presheaf.germ_res_apply]
  have hfrac := functionField_isFractionRing_of_isAffineOpen M V hv
  have h : Algebra.trdeg ℂ M.functionField = ↑d := hd
  rw [← trdeg_add_eq ℂ Γ(M, V), trdeg_eq_zero_iff.mpr hfrac.isAlgebraic, add_zero] at h
  let := M.presheaf.algebra_section_stalk t
  have := hv.isLocalization_stalk t
  have := hv.primeIdealOf_isMaximal_of_isClosed t hx
  have := Algebra.FiniteType.isNoetherianRing ℂ Γ(M, V)
  have he := norm_height d h (hv.primeIdealOf t).asIdeal
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (hv.primeIdealOf t).asIdeal
    (M.presheaf.stalk t.val), he]
  simp

private lemma height_transfer {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (r : X ⟶ Sℂ) (d : ℕ) (hd : nativeDiscPointHeight (p ≫ r) d)
    (e : X.functionField ≃+* M.functionField)
    (he : ∀ x : M, ∀ a : X.presheaf.stalk (p x),
      e (algebraMap (X.presheaf.stalk (p x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p.stalkMap x a)) :
    nativeDiscPointHeight r d := by
  let b := nativeDiscPointScalars r
  let a := nativeDiscPointScalars (p ≫ r)
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp b).toAlgebra
  let : Algebra ℂ M.functionField :=
    ((M.presheaf.germ ⊤ (genericPoint M) (by simp)).hom.comp a).toAlgebra
  have hg (c : ℂ) : e (algebraMap ℂ X.functionField c) = algebraMap ℂ M.functionField c := by
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by simp⟩⟩
    have : Nonempty (⊤ : M.Opens) := ⟨⟨genericPoint M, by simp⟩⟩
    have : Nonempty (p ⁻¹ᵁ ⊤) := ⟨⟨genericPoint M, by simp⟩⟩
    have h := he (genericPoint M) (X.presheaf.germ ⊤ _ (by simp) (b c))
    rw [X.algebraMap_germ_eq_germToFunctionField, p.germ_stalkMap_apply] at h
    have ha : a c = p.appTop (b c) := by
      unfold a b nativeDiscPointScalars
      rw [Scheme.Hom.comp_appTop]
      rfl
    change e (X.germToFunctionField ⊤ (b c)) = M.germToFunctionField ⊤ (a c)
    rw [ha]
    exact h.trans (M.algebraMap_germ_eq_germToFunctionField (U := p ⁻¹ᵁ ⊤)
      (x := genericPoint M) (by simp) (p.app ⊤ (b c)))
  let g : X.functionField ≃ₐ[ℂ] M.functionField := { e with commutes' := hg }
  have h : Algebra.trdeg ℂ X.functionField = Algebra.trdeg ℂ M.functionField :=
    le_antisymm (trdeg_le_of_injective g.toAlgHom g.injective)
      (trdeg_le_of_injective g.symm.toAlgHom g.symm.injective)
  exact h.trans hd

/-- Normalization gives the closed height on every affine neighborhood.
Compatibility on the prescribed stalk maps transports the scalar action. -/
theorem native_disc_marking_pointheight : nativeDiscMarkingPointheightContract := by
  intro M _ s _ d hd
  refine ⟨function_height s d hd, ?_⟩
  intro X _ p r hr e he
  exact height_transfer p r d (hr.symm ▸ hd) e he

end DifferentialGeometry.PDE.RicciFlow
end
