/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocalweights
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # A basis of rational differentials at every generization -/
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

local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Parameters at an over-base point give a nonzero rational determinant
and generate the top differential module inside the function field at
every generization. The identification with the coefficient field is fixed. -/
def nativeDiscPointDiffBasis {M : Scheme.{0}} [IsIntegral M] (s : M ⟶ Sℂ) : Prop :=
  ∀ {K : Type} [Field K] [Algebra ℂ K] (e : M.functionField ≃+* K),
    let ι := fun x : M => e.toRingHom.comp (algebraMap (M.presheaf.stalk x) M.functionField)
    ∀ y : ptsℂ s,
      let m := y.val (IsLocalRing.closedPoint ℂ)
      let c := (M.presheaf.germ ⊤ m (by simp)).hom.comp (nativeDiscPointScalars s)
      (∀ z, ι m (c z) = algebraMap ℂ K z) →
      ∀ (n : ℕ) (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K)),
      let Δ := fun (x : M) (u : Fin n → M.presheaf.stalk x) =>
        Q.det (fun j => KaehlerDifferential.D ℂ K (ι x (u j)))
      ∀ t : Fin n → M.presheaf.stalk m,
        IsLocalRing.maximalIdeal (M.presheaf.stalk m) = Ideal.span (Set.range t) →
        Δ m t ≠ 0 ∧ ∀ x : M, ∀ h : x ⤳ m,
          Δ x (fun j => M.presheaf.stalkSpecializes h (t j)) = Δ m t ∧
          ∀ u : Fin n → M.presheaf.stalk x, ∃ a : M.presheaf.stalk x,
            Δ x u = ι x a * Δ m t

/-- This differential calculation only needs local finite type and integrality. -/
def nativeDiscMarkingPointdiffbasisContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] (s : M ⟶ Sℂ) [LocallyOfFiniteType s],
    nativeDiscPointDiffBasis s

open private finite_local span_parameters deriv_value from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcotangent
open private eval_scalar from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointevaluation
open private field_det from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointjacratio
open KaehlerDifferential IsLocalRing

variable {K R S : Type} [Field K] [Algebra ℂ K] [CommRing R] [CommRing S] {n : ℕ}

private lemma stalk_expansion [Algebra ℂ R] (g : R →+* K)
    (hg : ∀ z, g (algebraMap ℂ R z) = algebraMap ℂ K z)
    (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K))
    (t : Fin n → R) (ht : Submodule.span R (Set.range fun i => D ℂ R (t i)) = ⊤) (r : R) :
    ∃ c : Fin n → R, D ℂ K (g r) = ∑ i, g (c i) • D ℂ K (g (t i)) := by
  have h : D ℂ R r ∈ Submodule.span R (Set.range fun i => D ℂ R (t i)) := by
    rw [ht]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp h
  refine ⟨c, Q.repr.injective ?_⟩
  ext j
  rw [_root_.map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  apply deriv_value g (fun x => Q.repr (D ℂ K (g x)) j) _ _ _ t r c hc.symm
  · intro a b
    simp only [map_add, Finsupp.add_apply]
  · intro a b
    simp only [map_mul, Derivation.leibniz, map_add, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  · intro z
    rw [hg, Derivation.map_algebraMap, _root_.map_zero, Finsupp.zero_apply]

private lemma fraction_expansion (g : R →+* K) (f : S →+* K)
    (ρ : R →+* S) (hf : ∀ r, f (ρ r) = g r)
    (t : Fin n → R)
    (ht : ∀ r, ∃ c : Fin n → R, D ℂ K (g r) = ∑ i, g (c i) • D ℂ K (g (t i)))
    (z : S) (a b : R) (hb : IsUnit (ρ b)) (he : f z * g b = g a) :
    ∃ c : Fin n → S, D ℂ K (f z) = ∑ i, f (c i) • D ℂ K (g (t i)) := by
  obtain ⟨p, hp⟩ := ht a
  obtain ⟨q, hq⟩ := ht b
  obtain ⟨k, hk⟩ := hb.exists_left_inv
  have hfk : f k * g b = 1 := by rw [← hf, ← map_mul, hk, map_one]
  have hd := congrArg (D ℂ K) he
  rw [Derivation.leibniz, hp, hq, add_comm, ← eq_sub_iff_add_eq] at hd
  refine ⟨fun i => k * (ρ (p i) - z * ρ (q i)), ?_⟩
  calc
    _ = f k • (g b • D ℂ K (f z)) := by rw [smul_smul, hfk, one_smul]
    _ = _ := by
      rw [hd, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_sub, map_mul, hf, hf, mul_smul, sub_smul, mul_smul]

private lemma fraction_nonzero {M : Scheme.{0}} [IsIntegral M] (m : M)
    (e : M.functionField ≃+* K)
    (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K))
    (t : Fin n → M.presheaf.stalk m) :
    let g := e.toRingHom.comp (algebraMap (M.presheaf.stalk m) M.functionField)
    (∀ r, ∃ c : Fin n → M.presheaf.stalk m, D ℂ K (g r) =
      ∑ i, g (c i) • D ℂ K (g (t i))) →
      Q.det (fun i => D ℂ K (g (t i))) ≠ 0 := by
  intro g ht
  let v := fun i => D ℂ K (g (t i))
  have hspan : Submodule.span K (range v) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (M.presheaf.stalk m) (e.symm z)
    have hgb : g b ≠ 0 :=
      (map_ne_zero_iff g (e.injective.comp (IsFractionRing.injective _ _))).mpr
        (nonZeroDivisors.ne_zero hb)
    have hz : z * g b = g a := by
      apply (eq_div_iff hgb).mp
      change z = e _ / e _
      rw [← map_div₀, hab, RingEquiv.apply_symm_apply]
    obtain ⟨c, hc⟩ := fraction_expansion g (RingHom.id K) g (fun _ => rfl) t ht z a b
      (isUnit_iff_ne_zero.mpr hgb) hz
    rw [RingHom.id_apply] at hc
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      (Set.mem_range_self i))
  exact ((Q.is_basis_iff_det (v := v)).mp
    ⟨linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge
      (Module.finrank_eq_card_basis Q).symm, hspan⟩).ne_zero

private lemma gen_fraction {M : Scheme.{0}} {x m : M} (h : x ⤳ m)
    (z : M.presheaf.stalk x) :
    ∃ a b : M.presheaf.stalk m, IsUnit (M.presheaf.stalkSpecializes h b) ∧
      z * M.presheaf.stalkSpecializes h b = M.presheaf.stalkSpecializes h a := by
  obtain ⟨U, hu, hm, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top m)
  let t : U := ⟨x, h.mem_open U.isOpen hm⟩
  let := M.presheaf.algebra_section_stalk t
  have := hu.isLocalization_stalk t
  let P := (hu.primeIdealOf t).asIdeal.primeCompl
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj P (show M.presheaf.stalk t.val from z)
  refine ⟨M.presheaf.germ U m hm a, M.presheaf.germ U m hm b.val, ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, M.presheaf.germ_stalkSpecializes]
    exact IsLocalization.map_units (M.presheaf.stalk t.val) b
  rw [← ConcreteCategory.comp_apply, M.presheaf.germ_stalkSpecializes,
    ← ConcreteCategory.comp_apply, M.presheaf.germ_stalkSpecializes]
  exact hab

private lemma det_expansion (g : R →+* K) (f : S →+* K)
    (Q : Module.Basis (Fin n) K (KaehlerDifferential ℂ K))
    (t : Fin n → R) (u : Fin n → S)
    (h : ∀ z, ∃ c : Fin n → S, D ℂ K (f z) = ∑ i, f (c i) • D ℂ K (g (t i))) :
    ∃ a : S, Q.det (fun i => D ℂ K (f (u i))) = f a * Q.det (fun i => D ℂ K (g (t i))) := by
  choose c hc using fun i => h (u i)
  let A := Matrix.of c
  let B := Matrix.of fun i j => Q.repr (D ℂ K (g (t i))) j
  have hB : (Matrix.of fun i j => Q.repr (D ℂ K (f (u i))) j) = A.map f * B := by
    ext i j
    rw [Matrix.of_apply, hc, _root_.map_sum, Finsupp.finsetSum_apply, Matrix.mul_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rfl
  refine ⟨A.det, ?_⟩
  rw [field_det, field_det, hB, Matrix.det_mul, RingHom.map_det]
  rfl

/-- Expand first on the given local ring. At a generization only invert
denominators which become units there. Nonvanishing is checked in the field. -/
theorem native_disc_marking_pointdiffbasis : nativeDiscMarkingPointdiffbasisContract := by
  intro M _ s _ K _ _ e ι y m c he n Q Δ t ht
  let R := M.presheaf.stalk m
  let := c.toAlgebra
  have : Algebra.EssFiniteType ℂ R := finite_local s m
  let ε := nativeDiscPointEvaluation y.val
  have : IsLocalHom ε := Scheme.isLocalHom_stalkClosedPointTo' y.val
  have hε (z) : ε (algebraMap ℂ R z) = z := eval_scalar s y.val y.property z
  have h := stalk_expansion (ι m) he Q t (span_parameters ε hε t ht)
  refine ⟨fraction_nonzero m e Q t h, ?_⟩
  intro x hx
  let ρ := (M.presheaf.stalkSpecializes hx).hom
  have hs (r) : ι x (ρ r) = ι m r := by
    have hgen : genericPoint M ⤳ x := (genericPoint_spec M).specializes trivial
    exact congrArg e (ConcreteCategory.congr_hom (M.presheaf.stalkSpecializes_comp hgen hx) r)
  constructor
  · change Q.det (fun i => D ℂ K (ι x (ρ (t i)))) = _
    simp_rw [hs]
    rfl
  intro u
  apply det_expansion (ι m) (ι x) Q t u
  intro z
  obtain ⟨a, b, hb, hab⟩ := gen_fraction hx z
  apply fraction_expansion (ι m) (ι x) ρ hs t h z a b hb
  rw [← hs, ← hs a, ← map_mul]
  exact congrArg (ι x) hab

end DifferentialGeometry.PDE.RicciFlow
end
