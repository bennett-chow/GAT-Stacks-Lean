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

/-! # Standard projective coordinate rings and actual stalks -/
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

/-- The ordinary ratio map embeds a neighborhood onto the germ of the zero set
of the kernel of the actual restriction to the standard affine open. -/
def nativeDiscPointPatchRing {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) : Prop :=
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y
  ∀ y : Y, ∃ (S : Set Y) (b : Fin (n + 1)),
    let W := Proj.basicOpen (gradeℂ n) (v b)
    let φ := (j.app W).hom.comp (Proj.awayToSection (gradeℂ n) (v b)).hom
    let a := (algebraMap (gradeℂ n 0) (Away (gradeℂ n) (v b))).comp (nativeDiscPointConstants n)
    let ρ := φ.comp (MvPolynomial.eval₂Hom a (fun i => Away.isLocalizationElem (hv b) (hv i)))
    IsOpen S ∧ y ∈ S ∧ (∀ x ∈ S, j (m x) ∈ W) ∧
    Topology.IsEmbedding (fun x : S => Z b x.val) ∧
    ∀ᶠ w in 𝓝 (Z b y), w ∈ Z b '' S ↔ w ∈ MvPolynomial.zeroLocus ℂ (RingHom.ker ρ)

/-- Use actual local rings for every complex zero and the given stalk at the center. -/
def nativeDiscMarkingPointpatchringContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] [JacobsonSpace M]
    (n : ℕ) (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j]
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) (d : ℕ),
    (∀ y, q y ≫ j ≫ baseℂ n = 𝟙 _) →
    (∀ x : M, IsClosed {x} → ringKrullDim (M.presheaf.stalk x) = d) →
    (∀ y, IsRegularLocalRing (M.presheaf.stalk (q y (IsLocalRing.closedPoint ℂ)))) →
    nativeDiscPointPatchRing n j q → nativeDiscPointJets n j q d

open MvPolynomial
open private evaluate_constant from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointconstants

private lemma ratios_onto {A D : Type} [CommRing A] [CommRing D] [Algebra A D]
    {l : ℕ} (c : ℂ →+* A) (hc : Function.Surjective c) (x : Fin l → D)
    (hx : Algebra.adjoin A (Set.range x) = ⊤) :
    Function.Surjective (eval₂Hom ((algebraMap A D).comp c) x) := by
  intro y
  have hy : y ∈ Algebra.adjoin A (Set.range x) := hx.symm ▸ Algebra.mem_top
  induction hy using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact ⟨X i, eval₂Hom_X' _ _ _⟩
  | algebraMap r =>
    obtain ⟨a, rfl⟩ := hc r
    exact ⟨C a, eval₂Hom_C _ _ _⟩
  | add a b _ _ h₁ h₂ =>
    obtain ⟨p, rfl⟩ := h₁
    obtain ⟨q, rfl⟩ := h₂
    exact ⟨p + q, map_add _ _ _⟩
  | mul a b _ _ h₁ h₂ =>
    obtain ⟨p, rfl⟩ := h₁
    obtain ⟨q, rfl⟩ := h₂
    exact ⟨p * q, map_mul _ _ _⟩

variable {M : Scheme.{0}} {l : ℕ} {U : M.Opens}

private lemma point_of_zero [JacobsonSpace M] (hu : IsAffineOpen U)
    (ρ : MvPolynomial (Fin l) ℂ →+* Γ(M, U)) (hρ : Function.Surjective ρ)
    (z : Fin l → ℂ) (hz : z ∈ zeroLocus ℂ (RingHom.ker ρ)) :
    ∃ t : U, IsClosed {t.val} ∧ (hu.primeIdealOf t).asIdeal.comap ρ = RingHom.ker (eval z) := by
  have hk : RingHom.ker ρ ≤ RingHom.ker (eval z) := fun p hp => hz p hp
  have : (RingHom.ker (eval z)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨C c, eval_C c⟩)
  let P := (RingHom.ker (eval z)).map ρ
  have hm : P.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hρ hk
  let w : PrimeSpectrum Γ(M, U) := ⟨P, hm.isPrime⟩
  let g : U ≃ₜ PrimeSpectrum Γ(M, U) := hu.isoSpec.hom.homeomorph
  refine ⟨g.symm w, ?_, ?_⟩
  · change g.symm w ∈ (Subtype.val : U → M) ⁻¹' closedPoints M
    rw [U.isOpenEmbedding'.preimage_closedPoints]
    change IsClosed {g.symm w}
    rw [← Set.image_singleton]
    exact g.symm.isClosedMap _ (w.isClosed_singleton_iff_isMaximal.mpr hm)
  have ht : hu.primeIdealOf (g.symm w) = w := g.apply_symm_apply w
  rw [ht]
  exact (Ideal.comap_map_of_surjective' ρ hρ _).trans (sup_of_le_left hk)

private lemma germ_prime (hu : IsAffineOpen U) (t : U) (a : Γ(M, U)) :
    M.presheaf.germ U t.val t.property a ∈ IsLocalRing.maximalIdeal (M.presheaf.stalk t.val) ↔
      a ∈ (hu.primeIdealOf t).asIdeal := by
  let := M.presheaf.algebra_section_stalk t
  have := hu.isLocalization_stalk t
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff (M.presheaf.stalk t.val)
    (hu.primeIdealOf t).asIdeal a

private lemma germ_present [IsIntegral M] (hu : IsAffineOpen U)
    (ρ : MvPolynomial (Fin l) ℂ →+* Γ(M, U)) (hρ : Function.Surjective ρ)
    (z : Fin l → ℂ) (t : U) (ht : (hu.primeIdealOf t).asIdeal.comap ρ = RingHom.ker (eval z)) :
    let f := (M.presheaf.germ U t.val t.property).hom.comp ρ
    RingHom.ker f = RingHom.ker ρ ∧
    (∀ p, f p ∈ IsLocalRing.maximalIdeal (M.presheaf.stalk t.val) ↔ eval z p = 0) ∧
    ∀ a : M.presheaf.stalk t.val, ∃ p s, eval z s ≠ 0 ∧ f p = a * f s := by
  intro f
  refine ⟨?_, ?_, ?_⟩
  · ext p
    rw [RingHom.mem_ker, RingHom.mem_ker]
    exact (germ_injective_of_isIntegral M t.val t.property).eq_iff' (_root_.map_zero _)
  · intro p
    exact (germ_prime hu t (ρ p)).trans (show p ∈ (hu.primeIdealOf t).asIdeal.comap ρ ↔
      eval z p = 0 by rw [ht, RingHom.mem_ker])
  intro a
  let := M.presheaf.algebra_section_stalk t
  have := hu.isLocalization_stalk t
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (hu.primeIdealOf t).asIdeal.primeCompl a
  obtain ⟨p, hp⟩ := hρ b
  obtain ⟨q, hq⟩ := hρ s.val
  refine ⟨p, q, ?_, ?_⟩
  · rw [Ne, ← RingHom.mem_ker, ← ht, Ideal.mem_comap, hq]
    exact s.property
  unfold f
  rw [RingHom.comp_apply, RingHom.comp_apply, hp, hq]
  exact hbs.symm

private lemma patch_stalk [IsIntegral M] [IsLocallyNoetherian M] [JacobsonSpace M]
    (hu : IsAffineOpen U) (ρ : MvPolynomial (Fin l) ℂ →+* Γ(M, U)) (hρ : Function.Surjective ρ)
    (d : ℕ) (hd : ∀ x : M, IsClosed {x} → ringKrullDim (M.presheaf.stalk x) = d)
    (x : U) (hr : IsRegularLocalRing (M.presheaf.stalk x.val))
    (w : Fin l → ℂ) (hw : (hu.primeIdealOf x).asIdeal.comap ρ = RingHom.ker (eval w))
    (z : Fin l → ℂ) (hz : z ∈ zeroLocus ℂ (RingHom.ker ρ)) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
      (f : MvPolynomial (Fin l) ℂ →+* R),
      RingHom.ker f = RingHom.ker ρ ∧
      (∀ p, f p ∈ IsLocalRing.maximalIdeal R ↔ eval z p = 0) ∧
      (∀ a : R, ∃ p t, eval z t ≠ 0 ∧ f p = a * f t) ∧
      d ≤ (IsLocalRing.maximalIdeal R).spanFinrank ∧
      (z = w → (IsLocalRing.maximalIdeal R).spanFinrank = d) := by
  obtain ⟨t, hc, ht⟩ := point_of_zero hu ρ hρ z hz
  obtain ⟨hk, hm, hf⟩ := germ_present hu ρ hρ z t ht
  refine ⟨M.presheaf.stalk t.val, inferInstance, inferInstance, inferInstance,
    (M.presheaf.germ U t.val t.property).hom.comp ρ, hk, hm, hf, ?_, ?_⟩
  · have h : (d : WithBot ℕ∞) ≤
        (IsLocalRing.maximalIdeal (M.presheaf.stalk t.val)).spanFinrank := by
      rw [← hd _ hc, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact WithBot.coe_le_coe.mpr (Ideal.height_le_spanFinrank _ Ideal.IsPrime.ne_top')
    exact_mod_cast h
  intro h
  have he : t = x := by
    apply hu.isoSpec.hom.homeomorph.injective
    apply PrimeSpectrum.ext
    apply Ideal.comap_injective_of_surjective ρ hρ
    exact ht.trans (h.symm ▸ hw.symm)
  have hh : IsRegularLocalRing (M.presheaf.stalk t.val) := he.symm ▸ hr
  have hdim := ((isRegularLocalRing_iff _).mp hh).trans (hd _ hc)
  exact_mod_cast hdim

private lemma prime_by_eval (hu : IsAffineOpen U) (t : U)
    (ρ : MvPolynomial (Fin l) ℂ →+* Γ(M, U))
    (ε : M.presheaf.stalk t.val →+* ℂ) [IsLocalHom ε] (z : Fin l → ℂ)
    (he : ε.comp ((M.presheaf.germ U t.val t.property).hom.comp ρ) = eval z) :
    (hu.primeIdealOf t).asIdeal.comap ρ = RingHom.ker (eval z) := by
  ext p
  rw [Ideal.mem_comap, ← germ_prime hu t, RingHom.mem_ker, ← he,
    RingHom.comp_apply, RingHom.comp_apply, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, ← isUnit_map_iff ε, isUnit_iff_ne_zero, not_ne_iff]

/-- Use degree-one generation and the closed immersion to present the full affine
ring. Localization gives the fractions at every zero of its prime kernel. -/
theorem native_disc_marking_pointpatchring : nativeDiscMarkingPointpatchringContract := by
  intro M _ _ _ n j _ Y _ q d hs hd hr h
  unfold nativeDiscPointJets
  intro m ε v hv Z y
  obtain ⟨S, b, h⟩ := h y
  dsimp only at h
  obtain ⟨ho, hy, hb, hj, hloc⟩ := h
  let W := Proj.basicOpen (gradeℂ n) (v b)
  let U := j ⁻¹ᵁ W
  let x : U := ⟨m y, hb y hy⟩
  have : Nonempty U := ⟨x⟩
  have hW := Proj.isAffineOpen_basicOpen (gradeℂ n) (v b) (hv b) Nat.one_pos
  have hu : IsAffineOpen U := hW.preimage j
  let φ := (j.app W).hom.comp (Proj.awayToSection (gradeℂ n) (v b)).hom
  let a := (algebraMap (gradeℂ n 0) (Away (gradeℂ n) (v b))).comp (nativeDiscPointConstants n)
  let ρ := φ.comp (eval₂Hom a (fun i => Away.isLocalizationElem (hv b) (hv i)))
  have hρ : Function.Surjective ρ := by
    let e := Proj.basicOpenIsoAway (gradeℂ n) (v b) (hv b) Nat.one_pos
    have hφ : Function.Surjective φ :=
      (j.app_surjective W hW).comp e.commRingCatIsoToRingEquiv.surjective
    have hg := native_disc_marking_pointgrading n
    exact hφ.comp (ratios_onto (nativeDiscPointConstants n) hg.2.2.1.surjective _
      (native_disc_proj_span (gradeℂ n) v hv hg.2.1 b))
  have he : (ε y).comp ((M.presheaf.germ U x.val x.property).hom.comp ρ) = eval (Z b y) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, ρ, eval₂Hom_C, eval_C]
      have hh := evaluate_constant (gradeℂ n) j (nativeDiscPointConstants n) (v b) (hv b)
        q y (hs y) (hb y hy) r
      rw [nativeDiscPatchEval, dite_eq_left (hb y hy)] at hh
      exact hh
    intro i
    simp only [RingHom.comp_apply, ρ, eval₂Hom_X', eval_X]
    unfold Z
    rw [nativeDiscPatchEval, dite_eq_left (hb y hy)]
    rfl
  have : IsLocalHom (ε y) := Scheme.isLocalHom_stalkClosedPointTo' (q y)
  have ht := prime_by_eval hu x ρ (ε y) (Z b y) he
  have : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  have hk : vanishingIdeal ℂ (zeroLocus ℂ (RingHom.ker ρ)) = RingHom.ker ρ :=
    MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  refine ⟨S, b, zeroLocus ℂ (RingHom.ker ρ), ho, hy, hb, hj, hloc, by rw [hk], ?_⟩
  intro z hz
  rw [hk]
  exact patch_stalk hu ρ hρ d hd x (hr y) (Z b y) ht z hz

end DifferentialGeometry.PDE.RicciFlow
end
