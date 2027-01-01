/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointsigma
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Canonical pullback and normalized pluricanonical ratios -/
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

open Classical in
/-- Express the discrepancy by the order of the same pluricanonical ratio that
enters the regular density. Use the basis wedge with coefficient one. -/
def nativeDiscPointCanonicalField {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (D : V → ℝ) : Prop :=
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let I := Fin (Module.finrank ℂ F)
  letI : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  ∃ (Q : Module.Basis I X.functionField (KaehlerDifferential ℂ X.functionField))
      (E : Module.Basis I ℂ F) (ℓ : ℕ)
      (U : X → X.Opens) (d : X → X.functionField)
      (C : ℝ) (N : X → ℕ) (b : ∀ j, Fin (N j) → Γ(X, U j))
      (h : ∀ j, (Fin (N j) → ℂ) → ℝ),
    let x := fun g : Spec (CommRingCat.of ℂ) ⟶ X => g (IsLocalRing.closedPoint ℂ)
    let q := fun j g (hg : x g ∈ U j) i =>
      nativeDiscPointEvaluation g (X.presheaf.germ (U j) (x g) hg (b j i))
    let S := fun j g => if hg : x g ∈ U j then h j (q j g hg) else 1
    let R := fun t : I → X.functionField =>
      (Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i)))⁻¹
    0 < C ∧
    (∀ j g, g ≫ sX = 𝟙 _ → ∀ hg : x g ∈ U j,
      ContDiffAt ℝ ∞ (h j) (q j g hg) ∧ 0 < h j (q j g hg)) ∧
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ j v, zV v ∈ U j →
      (∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w) ∧
      ∀ (W : X.Opens) (hW : zV v ∈ W) (s : I → Γ(X, W)) (ψ : V → I → ℂ),
        (∀ᶠ v' in 𝓝 v, ∃ hv : zV v' ∈ W, ∀ l, ψ v' l =
          nativeDiscPointEvaluation (rV v') (X.presheaf.germ W (zV v') hv (s l))) →
        let A := (Pi.basisFun ℂ I).det.compLinearMap
          (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ v : F →L[ℂ] (I → ℂ)).toLinearMap
        A ≠ 0 →
        let t := fun i => algebraMap (X.presheaf.stalk (zV v)) X.functionField
          (X.presheaf.germ W (zV v) hW (s i))
        ∀ u : X.presheaf.stalk (zV v), IsUnit u →
          algebraMap (X.presheaf.stalk (zV v)) X.functionField u = R t ^ ℓ / d j →
          let σ := nativeDiscPointEvaluation (rV v) u
          D v = C * (‖σ * A E ^ ℓ‖ ^ 2 / S j (rV v)) ^ (1 / (ℓ : ℝ))) ∧
  ∀ p : Y, ∃ b : I → M.presheaf.stalk (m p),
    let t := fun i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField (b i))
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range b) ∧
    R t ≠ 0 ∧ ∀ x : M, x ⤳ m p → Order.coheight x = 1 →
      (Scheme.ord (X := M) (e (R t ^ ℓ / d (p₀ (m p)))) x : ℝ) =
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x

/-- The pullback is fixed before choosing any chart, basis, index or density.
Normalizing the top form changes neither the density nor the order test. -/
def nativeDiscMarkingPointcanonicalfieldContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (O : X.Opens), Nonempty O → IsIso (p₀ ∣_ O) →
    ∃ e : X.functionField ≃+* M.functionField,
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) ∧
    (∀ f : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        f (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) → f = e) ∧
    ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (D : V → ℝ),
    nativeDiscPointCanonicalField p₀ e F P z α sX rV χ D ↔
      nativeDiscPointOrders p₀ F P z α sX rV χ D

variable {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]

private lemma canonical_pullback (p : M ⟶ X) (O : X.Opens) (hO : Nonempty O)
    (hi : IsIso (p ∣_ O)) :
    ∃ e : X.functionField ≃+* M.functionField,
      ∀ x : M, ∀ a : X.presheaf.stalk (p x),
        e (algebraMap (X.presheaf.stalk (p x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p.stalkMap x a) := by
  obtain ⟨e, he⟩ := native_disc_graph_field p O hO hi
  refine ⟨e.symm, ?_⟩
  intro x a
  obtain ⟨U, hx, t, rfl⟩ := X.presheaf.exists_germ_eq a
  have : Nonempty U := ⟨⟨p x, hx⟩⟩
  have : Nonempty (p ⁻¹ᵁ U) := ⟨⟨x, hx⟩⟩
  rw [X.algebraMap_germ_eq_germToFunctionField, p.germ_stalkMap_apply]
  refine Eq.trans ?_ (M.algebraMap_germ_eq_germToFunctionField
    (U := p ⁻¹ᵁ U) (x := x) hx (p.app U t)).symm
  apply e.injective
  rw [RingEquiv.apply_symm_apply]
  simpa [Scheme.Hom.appLE] using (he U (p ⁻¹ᵁ U) le_rfl t).symm

private lemma canonical_ratio_ord [IsLocallyNoetherian M]
    (e : X.functionField ≃+* M.functionField)
    (x : M) {f g : X.functionField} (hf : f ≠ 0) (hg : g ≠ 0) (n : ℕ) :
    (Scheme.ord (X := M) (e (f ^ n / g)) x : ℝ) =
      (n : ℝ) * Scheme.ord (X := M) (e f) x - Scheme.ord (X := M) (e g) x := by
  have h₁ := (map_ne_zero_iff e e.injective).mpr hf
  have h₂ := (map_ne_zero_iff e e.injective).mpr hg
  have hp (i : ℕ) : Scheme.ord (X := M) (e f ^ i) x = (i : ℤ) * Scheme.ord (X := M) (e f) x := by
    induction i with
    | zero =>
      have h := Scheme.ord_mul (X := M) (x := x) (one_ne_zero (α := M.functionField)) h₁
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      exact add_right_cancel (h.symm.trans (zero_add _).symm)
    | succ i ih =>
      rw [pow_succ, Scheme.ord_mul (pow_ne_zero _ h₁) h₁, ih, Nat.cast_succ, add_mul, one_mul]
  have h := Scheme.ord_mul (X := M) (x := x) (div_ne_zero (pow_ne_zero n h₁) h₂) h₂
  rw [div_mul_cancel₀ _ h₂, hp] at h
  rw [map_div₀, map_pow, eq_sub_iff_add_eq]
  exact_mod_cast h.symm

private lemma canonical_ratio_scale {K : Type*} [Field K] (a b d : K) (n : ℕ) :
    b⁻¹ ^ n / (d / a ^ n) = (a / b) ^ n / d := by
  rw [div_div_eq_mul_div, div_eq_mul_inv a b, mul_pow, mul_comm (a ^ n)]


section
variable [IsLocallyNoetherian M] (p₀ : M ⟶ X) (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (D : V → ℝ)

private lemma canonical_to_orders
    (he : ∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) :
    nativeDiscPointCanonicalField p₀ e F P z α sX rV χ D →
      nativeDiscPointOrders p₀ F P z α sX rV χ D := by
  classical
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  rintro ⟨Q, E, ℓ, U, d, C, N, b, B, hc, hB, hℓ, hd, ht, hreg, hloc⟩
  refine ⟨Q, 1, e, E, ℓ, U, d, C, N, b, B, hc, hB, one_ne_zero, hℓ, hd, ht, he, ?_, ?_⟩
  · simpa only [one_div] using hreg
  intro p
  obtain ⟨t, hm, hn, ho⟩ := hloc p
  refine ⟨t, hm, ?_, ?_⟩
  · simpa only [one_div] using hn
  intro x hx hx'
  have h := ho x hx hx'
  rw [canonical_ratio_ord e x hn (hd (p₀ (m p))).2 ℓ, sub_eq_iff_eq_add'] at h
  simpa only [one_div] using h

private lemma orders_to_canonical
    (hu : ∀ f : X.functionField ≃+* M.functionField,
      (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        f (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) → f = e) :
    nativeDiscPointOrders p₀ F P z α sX rV χ D →
      nativeDiscPointCanonicalField p₀ e F P z α sX rV χ D := by
  classical
  let m := fun y => P y (IsLocalRing.closedPoint ℂ)
  rintro ⟨Q, a, f, E, ℓ, U, d, C, N, b, B, hc, hB, ha, hℓ, hd, ht, hf, hreg, hloc⟩
  obtain rfl := hu f hf
  refine ⟨Q, E, ℓ, U, (fun j => d j / a ^ ℓ), C, N, b, B, hc, hB, hℓ, ?_, ?_, ?_, ?_⟩
  · exact fun j => ⟨(hd j).1, div_ne_zero (hd j).2 (pow_ne_zero ℓ ha)⟩
  · intro j x hx
    obtain ⟨u, hunit, hj⟩ := ht j x hx
    exact ⟨u, hunit, by dsimp only; rw [hj, mul_div_assoc]⟩
  · simpa only [canonical_ratio_scale] using hreg
  intro p
  obtain ⟨t, hm, hn, ho⟩ := hloc p
  refine ⟨t, hm, ?_, ?_⟩
  · rw [Ne, inv_eq_zero]
    intro hzero
    exact hn (by dsimp only; rw [hzero, div_zero])
  intro x hx hx'
  rw [canonical_ratio_scale, canonical_ratio_ord _ x hn (hd (p₀ (m p))).2 ℓ,
    sub_eq_iff_eq_add']
  exact ho x hx hx'
end

/-- Derive the pullback first. Dividing every local equation by the same power
of the numerator preserves all transition units and both uses of the ratio. -/
theorem native_disc_marking_pointcanonicalfield : nativeDiscMarkingPointcanonicalfieldContract := by
  classical
  intro M _ _ X _ p₀ O hO hi
  obtain ⟨e, he⟩ := canonical_pullback p₀ O hO hi
  have hu (f : X.functionField ≃+* M.functionField)
      (hf : ∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
        f (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
          algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) : f = e := by
    apply RingEquiv.toRingHom_injective
    apply IsFractionRing.ringHom_ext (A := X.presheaf.stalk (p₀ (genericPoint M)))
    exact fun b => (hf _ b).trans (he _ b).symm
  refine ⟨e, he, hu, ?_⟩
  intro F _ _ _ Y P δ _ z α sX V _ _ _ rV χ D
  exact ⟨canonical_to_orders p₀ e F P z α sX rV χ D he,
    orders_to_canonical p₀ e F P z α sX rV χ D hu⟩

end DifferentialGeometry.PDE.RicciFlow
end
