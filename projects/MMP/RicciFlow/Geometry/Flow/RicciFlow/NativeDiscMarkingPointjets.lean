/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointminors
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Cotangent dimension and the actual affine Jacobian -/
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

/-- The affine coordinate ring maps to the local ring by fractions at the given point.
Bound the number of generators from below everywhere and attain it at the center. -/
def nativeDiscPointJets {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) (d : ℕ) : Prop :=
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y
  ∀ y : Y, ∃ (S : Set Y) (b : Fin (n + 1)) (V : Set (Fin (n + 1) → ℂ)),
    IsOpen S ∧ y ∈ S ∧ (∀ x ∈ S, j (m x) ∈ Proj.basicOpen (gradeℂ n) (v b)) ∧
    Topology.IsEmbedding (fun x : S => Z b x.val) ∧
    (∀ᶠ w in 𝓝 (Z b y), w ∈ Z b '' S ↔ w ∈ V) ∧
    V = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) ∧
    ∀ z ∈ V, ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
      (f : MvPolynomial (Fin (n + 1)) ℂ →+* R),
      RingHom.ker f = MvPolynomial.vanishingIdeal ℂ V ∧
      (∀ p, f p ∈ IsLocalRing.maximalIdeal R ↔ MvPolynomial.eval z p = 0) ∧
      (∀ a : R, ∃ p t, MvPolynomial.eval z t ≠ 0 ∧ f p = a * f t) ∧
      d ≤ (IsLocalRing.maximalIdeal R).spanFinrank ∧
      (z = Z b y → (IsLocalRing.maximalIdeal R).spanFinrank = d)

/-- Compute the cotangent dimension in any such affine local presentation,
and use the same finite polynomial generators across the whole patch. -/
def nativeDiscMarkingPointjetsContract : Prop :=
  (∀ {n l : ℕ} (P : Fin l → MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ)
    {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (f : MvPolynomial (Fin n) ℂ →+* R),
    RingHom.ker f = Ideal.span (Set.range P) →
    (∀ p, f p ∈ IsLocalRing.maximalIdeal R ↔ MvPolynomial.eval z p = 0) →
    (∀ a : R, ∃ p t, MvPolynomial.eval z t ≠ 0 ∧ f p = a * f t) →
      (IsLocalRing.maximalIdeal R).spanFinrank +
        (Matrix.of fun i a => MvPolynomial.eval z (MvPolynomial.pderiv a (P i))).rank = n) ∧
  ∀ {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) (d : ℕ),
    nativeDiscPointJets n j q d → nativeDiscPointMinors n j q d

open IsLocalRing MvPolynomial

section Jets

variable {n l : ℕ} {R : Type} [CommRing R] [IsLocalRing R]
local notation "B" => MvPolynomial (Fin n) ℂ

private def gradientRow (z : Fin n → ℂ) : B →ₗ[ℂ] (Fin n → ℂ) where
  toFun p i := eval z (pderiv i p)
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp [Algebra.smul_def, algebraMap_eq]

private lemma row_mul (z : Fin n → ℂ) (p q : B) :
    gradientRow z (p * q) = eval z p • gradientRow z q + eval z q • gradientRow z p := by
  ext i
  change eval z (pderiv i (p * q)) = eval z p * eval z (pderiv i q) +
    eval z q * eval z (pderiv i p)
  rw [pderiv_mul, map_add, map_mul, map_mul]
  ring

private lemma row_variable (z : Fin n → ℂ) (i : Fin n) :
    gradientRow z (X i) = Pi.single i 1 := by
  ext j
  change eval z (pderiv j (X i)) = _
  by_cases h : i = j
  · subst j
    simp
  simp [pderiv_X_of_ne h, Pi.single_eq_of_ne (Ne.symm h)]

private lemma row_relation (P : Fin l → B) (z : Fin n → ℂ) (f : B →+* R)
    (hi : RingHom.ker f = Ideal.span (Set.range P))
    (hz : ∀ p, f p ∈ maximalIdeal R ↔ eval z p = 0)
    (p : B) (hp : f p = 0) :
    gradientRow z p ∈ Submodule.span ℂ (Set.range (gradientRow z ∘ P)) := by
  have h : p ∈ Ideal.span (Set.range P) := hi ▸ (show p ∈ RingHom.ker f from hp)
  have he : ∀ q ∈ Ideal.span (Set.range P), eval z q = 0 := by
    rw [← hi]
    intro q hq
    exact (hz q).mp (by rw [RingHom.mem_ker.mp hq]; exact zero_mem _)
  clear hp
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero => rw [_root_.map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx ih =>
    rw [smul_eq_mul, row_mul, he x hx, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ ih

private lemma square_numerator (z : Fin n → ℂ) (f : B →+* R)
    (hz : ∀ p, f p ∈ maximalIdeal R ↔ eval z p = 0)
    (hf : ∀ a : R, ∃ p t, eval z t ≠ 0 ∧ f p = a * f t)
    (a : R) (ha : a ∈ maximalIdeal R ^ 2) :
    ∃ p t : B, eval z t ≠ 0 ∧ f p = a * f t ∧ eval z p = 0 ∧ gradientRow z p = 0 := by
  rw [pow_two] at ha
  refine Submodule.smul_induction_on ha ?_ ?_
  · intro u hu v hv
    obtain ⟨p, s, hs, hp⟩ := hf u
    obtain ⟨q, t, ht, hq⟩ := hf v
    have h₁ := (hz p).mp (hp.symm ▸ Ideal.mul_mem_right _ _ hu)
    have h₂ := (hz q).mp (hq.symm ▸ Ideal.mul_mem_right _ _ hv)
    refine ⟨p * q, s * t, by rw [map_mul]; exact mul_ne_zero hs ht, ?_, ?_, ?_⟩
    · rw [smul_eq_mul, map_mul, hp, hq, map_mul]; ring
    · simp [h₁]
    · simp [row_mul, h₁, h₂]
  intro u v h₁ h₂
  obtain ⟨p, s, hs, hp, hp₀, hp₁⟩ := h₁
  obtain ⟨q, t, ht, hq, hq₀, hq₁⟩ := h₂
  refine ⟨p * t + q * s, s * t, by rw [map_mul]; exact mul_ne_zero hs ht, ?_, ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, hp, hq, map_mul]; ring
  · simp [hp₀, hq₀]
  · simp [row_mul, hp₀, hq₀, hp₁, hq₁]

private lemma row_onto (z v : Fin n → ℂ) :
    ∃ p : B, eval z p = 0 ∧ gradientRow z p = v := by
  let p := ∑ i, v i • (X i : B)
  refine ⟨p - C (eval z p), by simp, ?_⟩
  have hc (c : ℂ) : gradientRow z (C c) = 0 := by
    ext i
    change eval z (pderiv i (C c)) = 0
    simp
  rw [map_sub, hc, sub_zero]
  simp only [p, _root_.map_sum, map_smul, row_variable]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma row_square (P : Fin l → B) (z : Fin n → ℂ) (f : B →+* R)
    (hi : RingHom.ker f = Ideal.span (Set.range P))
    (hz : ∀ p, f p ∈ maximalIdeal R ↔ eval z p = 0)
    (hf : ∀ a : R, ∃ p t, eval z t ≠ 0 ∧ f p = a * f t)
    (p : B) (hp : eval z p = 0) (hs : f p ∈ maximalIdeal R ^ 2) :
    gradientRow z p ∈ Submodule.span ℂ (Set.range (gradientRow z ∘ P)) := by
  obtain ⟨q, t, ht, hq, _, hq'⟩ := square_numerator z f hz hf _ hs
  have h := row_relation P z f hi hz (p * t - q) (by rw [map_sub, map_mul, hq, sub_self])
  rw [map_sub, hq', sub_zero, row_mul, hp, zero_smul, zero_add] at h
  simpa only [inv_smul_smul₀ ht] using
    (Submodule.span ℂ (Set.range (gradientRow z ∘ P))).smul_mem (eval z t)⁻¹ h

variable [Algebra ℂ R]

private lemma cotangent_row (z : Fin n → ℂ) (f : B →+* R)
    (hc : ∀ c, algebraMap ℂ R c = f (C c))
    (hz : ∀ p, f p ∈ maximalIdeal R ↔ eval z p = 0) :
    ∃ T : (Fin n → ℂ) →ₗ[ℂ] CotangentSpace R,
      ∀ (p : B) (hp : eval z p = 0), T (gradientRow z p) =
        (maximalIdeal R).toCotangent ⟨f p, (hz p).mpr hp⟩ := by
  let m := maximalIdeal R
  let D : B → m := fun p =>
    ⟨f (p - C (eval z p)), (hz _).mpr (by simp)⟩
  let u := fun p => m.toCotangent (D p)
  let T := Fintype.linearCombination ℂ (fun i => u (X i))
  have he (p : B) : T (gradientRow z p) = u p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h : gradientRow z (C a) = 0 := by
        ext i
        change eval z (pderiv i (C a)) = 0
        simp
      have hD : D (C a) = 0 := by
        apply Subtype.ext
        change f (C a - C (eval z (C a))) = 0
        simp
      simp [h, u, hD]
    | add p q hp hq =>
      have hD : D (p + q) = D p + D q := by
        apply Subtype.ext
        change f (p + q - C (eval z (p + q))) =
          f (p - C (eval z p)) + f (q - C (eval z q))
        simp only [map_add, map_sub]
        abel
      rw [map_add, map_add, hp, hq]
      exact (congrArg m.toCotangent hD |>.trans (map_add _ _ _)).symm
    | mul_X p i hp =>
      have hx : T (gradientRow z (X i)) = u (X i) := by simp [T, row_variable]
      rw [row_mul, map_add, map_smul, map_smul, hp, hx]
      unfold u
      rw [← m.toCotangent.map_smul_of_tower, ← m.toCotangent.map_smul_of_tower, ← map_add]
      apply m.toCotangent_eq.mpr
      have hprod := Ideal.mul_mem_mul (D p).property (D (X i)).property
      rw [pow_two]
      convert (m * m).neg_mem hprod using 1
      simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Algebra.smul_def]
      change algebraMap ℂ R (eval z p) * f (X i - C (eval z (X i))) +
        algebraMap ℂ R (eval z (X i)) * f (p - C (eval z p)) -
        f (p * X i - C (eval z (p * X i))) =
          -(f (p - C (eval z p)) * f (X i - C (eval z (X i))))
      simp only [hc, map_sub, map_mul]
      ring
  refine ⟨T, fun p hp => (he p).trans (congrArg m.toCotangent ?_)⟩
  apply Subtype.ext
  change f (p - C (eval z p)) = f p
  simp [hp]

private lemma jets_residue (z : Fin n → ℂ) (f : B →+* R)
    (hc : ∀ c, algebraMap ℂ R c = f (C c))
    (hz : ∀ p, f p ∈ maximalIdeal R ↔ eval z p = 0)
    (hf : ∀ a : R, ∃ p t, eval z t ≠ 0 ∧ f p = a * f t) :
    Function.Bijective (algebraMap ℂ (ResidueField R)) := by
  refine ⟨(algebraMap ℂ (ResidueField R)).injective, ?_⟩
  have he (p : B) : residue R (f p) = algebraMap ℂ (ResidueField R) (eval z p) := by
    change residue R (f p) = residue R (algebraMap ℂ R (eval z p))
    rw [hc, ← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff, hz]
    simp
  intro b
  obtain ⟨a, rfl⟩ := residue_surjective b
  obtain ⟨p, t, ht, hp⟩ := hf a
  refine ⟨eval z p / eval z t, ?_⟩
  rw [map_div₀, div_eq_iff ((map_ne_zero (algebraMap ℂ (ResidueField R))).mpr ht),
    ← he, ← he, hp, map_mul]

private lemma jets_exact (P : Fin l → B) (z : Fin n → ℂ) (f : B →+* R)
    (hc : ∀ c, algebraMap ℂ R c = f (C c))
    (hi : RingHom.ker f = Ideal.span (Set.range P))
    (hz : ∀ p, f p ∈ maximalIdeal R ↔ eval z p = 0)
    (hf : ∀ a : R, ∃ p t, eval z t ≠ 0 ∧ f p = a * f t) :
    ∃ T : (Fin n → ℂ) →ₗ[ℂ] CotangentSpace R, Function.Surjective T ∧
      LinearMap.ker T = Submodule.span ℂ (Set.range (gradientRow z ∘ P)) := by
  obtain ⟨T, hT⟩ := cotangent_row z f hc hz
  let m := maximalIdeal R
  refine ⟨T, ?_, le_antisymm ?_ ?_⟩
  · intro u
    obtain ⟨a, rfl⟩ := m.toCotangent_surjective u
    obtain ⟨p, t, ht, hp⟩ := hf a.val
    have h₀ := (hz p).mp (hp.symm ▸ Ideal.mul_mem_right _ _ a.property)
    refine ⟨(eval z t)⁻¹ • gradientRow z p, ?_⟩
    rw [map_smul, hT p h₀, inv_smul_eq_iff₀ ht, ← m.toCotangent.map_smul_of_tower]
    apply m.toCotangent_eq.mpr
    simp only [Submodule.coe_smul_of_tower, Algebra.smul_def, hc]
    change f p - f (C (eval z t)) * a.val ∈ m ^ 2
    rw [hp, mul_comm (f _), ← mul_sub, ← map_sub, pow_two]
    exact Ideal.mul_mem_mul a.property ((hz _).mpr (by simp))
  · intro v hv
    obtain ⟨p, hp, rfl⟩ := row_onto z v
    rw [LinearMap.mem_ker, hT p hp, Ideal.toCotangent_eq_zero] at hv
    exact row_square P z f hi hz hf p hp hv
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hp : f (P i) = 0 := RingHom.mem_ker.mp (by
      rw [hi]
      exact Ideal.subset_span (Set.mem_range_self i))
    have h₀ := (hz (P i)).mp (by rw [hp]; exact zero_mem _)
    change T (gradientRow z (P i)) = 0
    rw [hT _ h₀, Ideal.toCotangent_eq_zero]
    change f (P i) ∈ maximalIdeal R ^ 2
    rw [hp]
    exact zero_mem _

omit [Algebra ℂ R] in
private lemma jets_rank [IsNoetherianRing R] (P : Fin l → B) (z : Fin n → ℂ) (f : B →+* R)
    (hi : RingHom.ker f = Ideal.span (Set.range P))
    (hz : ∀ p, f p ∈ maximalIdeal R ↔ eval z p = 0)
    (hf : ∀ a : R, ∃ p t, eval z t ≠ 0 ∧ f p = a * f t) :
    (maximalIdeal R).spanFinrank +
      (Matrix.of fun i a => eval z (pderiv a (P i))).rank = n := by
  let : Algebra ℂ R := (f.comp C).toAlgebra
  have hc (c : ℂ) : algebraMap ℂ R c = f (C c) := rfl
  obtain ⟨T, ht, hker⟩ := jets_exact P z f hc hi hz hf
  have h := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr ht, finrank_top, hker, Module.finrank_pi,
    Fintype.card_fin] at h
  have : IsScalarTower ℂ (ResidueField R) (CotangentSpace R) := by
    constructor
    intro c r x
    obtain ⟨a, rfl⟩ := residue_surjective r
    exact smul_assoc c a x
  have hr := Module.finrank_mul_finrank ℂ (ResidueField R) (CotangentSpace R)
  rw [Module.finrank_of_bijective_algebraMap (jets_residue z f hc hz hf), one_mul] at hr
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hr, Matrix.rank_eq_finrank_span_row]
  exact h

end Jets

/-- Cleared denominators preserve first-order relations modulo the square of the
maximal ideal. Rank and nullity give the dimension, with one generator list on V. -/
theorem native_disc_marking_pointjets : nativeDiscMarkingPointjetsContract := by
  refine ⟨fun P z _ _ _ _ f => jets_rank P z f, ?_⟩
  intro M n j Y _ q d h
  unfold nativeDiscPointMinors
  intro m ε v hv Z y
  obtain ⟨S, b, V, ho, hy, hb, hj, he, hV, hlocal⟩ := h y
  obtain ⟨l, P, hP⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (vanishingIdeal ℂ V))
  refine ⟨S, b, V, l, P, ho, hy, hb, hj, he, hV, hP, ?_⟩
  intro A
  have ha : Z b y ∈ V := he.self_of_nhds.mp ⟨y, hy, rfl⟩
  have hd : d + (A (Z b y)).rank = n + 1 := by
    obtain ⟨R, _, _, _, f, hi, hz, hf, _, hd⟩ := hlocal _ ha
    rw [← hd rfl]
    exact jets_rank P _ f (hi.trans hP.symm) hz hf
  refine ⟨hd, ?_⟩
  intro z hz
  obtain ⟨R, _, _, _, f, hi, hm, hf, hle, _⟩ := hlocal z hz
  have hr : (maximalIdeal R).spanFinrank + (A z).rank = n + 1 :=
    jets_rank P z f (hi.trans hP.symm) hm hf
  omega

end DifferentialGeometry.PDE.RicciFlow
end
