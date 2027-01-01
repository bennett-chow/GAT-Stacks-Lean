/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdiffbasis
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Klt discrepancies on the actual divisorial differential modules -/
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

/-- The resolution discrepancy identity is tested at each prime divisor.
The coefficient of the chosen canonical form has order that of the inverse
of a generator of the local top differentials in the rational frame. -/
def nativeDiscPointKltOrders {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ) : Prop :=
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let I := Fin (Module.finrank ℂ F)
  letI : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  let zX := fun g : Sℂ ⟶ X => g (IsLocalRing.closedPoint ℂ)
  let Y₀ : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hY : ∀ k, Y₀ k ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun a g l => nativeDiscPatchEval (gradeℂ n) i zX
    (fun g => nativeDiscPointEvaluation g) (Y₀ a)
    (Away.isLocalizationElem (hY a) (hY l)) g
  ∃ (Q : Module.Basis I X.functionField (KaehlerDifferential ℂ X.functionField))
      (E : Module.Basis I ℂ F) (ℓ : ℕ)
      (U : X → X.Opens) (d : X → X.functionField)
      (C : ℝ) (a : X → Fin (n + 1)) (S : X → (Sℂ ⟶ X) → ℝ),
    let R := fun t : I → X.functionField =>
      (Q.det (fun i => KaehlerDifferential.D ℂ X.functionField (t i)))⁻¹
    0 < C ∧
    (∀ j, U j ≤ i ⁻¹ᵁ Proj.basicOpen (gradeℂ n) (Y₀ (a j)) ∧
      ∀ g, g ≫ sX = 𝟙 _ → zX g ∈ U j → 0 < S j g ∧
        ∃ h : (Fin (n + 1) → ℂ) → ℝ, ∀ᶠ w in 𝓝 (Z (a j) g),
          ContDiffAt ℝ ∞ h w ∧
          ∀ g', g' ≫ sX = 𝟙 _ → zX g' ∈ U j → Z (a j) g' = w → h w = S j g') ∧
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ j v, zV v ∈ U j →
      (∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w) ∧
      ∃ a : X.presheaf.stalk (zV v), IsUnit a ∧
        d j = algebraMap (X.presheaf.stalk (zV v)) X.functionField a * d (zV v) ∧
        S (zV v) (rV v) = ‖nativeDiscPointEvaluation (rV v) a‖ ^ 2 * S j (rV v)) ∧
    (∀ v, ∃ (W : X.Opens) (hW : zV v ∈ W) (s : I → Γ(X, W)) (ψ : V → I → ℂ),
      let g := fun i => X.presheaf.germ W (zV v) hW (s i)
      IsLocalRing.maximalIdeal (X.presheaf.stalk (zV v)) = Ideal.span (Set.range g) ∧
      (∀ᶠ v' in 𝓝 v, ∃ hv : zV v' ∈ W, ∀ l, ψ v' l =
        nativeDiscPointEvaluation (rV v') (X.presheaf.germ W (zV v') hv (s l))) ∧
      let A := (Pi.basisFun ℂ I).det.compLinearMap
        (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ v : F →L[ℂ] (I → ℂ)).toLinearMap
      let t := fun i => algebraMap (X.presheaf.stalk (zV v)) X.functionField (g i)
      ∃ u : X.presheaf.stalk (zV v), IsUnit u ∧
        algebraMap (X.presheaf.stalk (zV v)) X.functionField u = R t ^ ℓ / d (zV v) ∧
        let σ := nativeDiscPointEvaluation (rV v) u
        let μ := C * (‖σ * A E ^ ℓ‖ ^ 2 / S (zV v) (rV v)) ^ (1 / (ℓ : ℝ))
        let eR := complexRealBasis E
        ∀ r ∈ Ioo 0 T,
          let f := fun y => (1 - r / T) * H v y + r / T * K v y + Φ r y
          let G := Matrix.of fun i j => localDdc f v (eR i) (J v (eR j))
          ∃ w : ℝ, HasDerivAt (fun t => Φ t v) w r ∧
            μ * Real.exp (w / 2) = ((Module.finrank ℂ F).factorial : ℝ) * Real.sqrt G.det) ∧
  ∀ x : M, Order.coheight x = 1 →
    let A := M.presheaf.stalk x
    let δx := fun u : I → A => e (Q.det fun l => KaehlerDifferential.D ℂ X.functionField
      (e.symm (algebraMap A M.functionField (u l))))
    ∃ g : M.functionField, g ≠ 0 ∧
      Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
      (ℓ : ℝ) * Scheme.ord (X := M) g⁻¹ x =
        (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
          ℓ * ∑ j, Set.indicator {z j} (fun _ => α j) x

/-- Transfer the given discrepancy from the generic points of the prime
divisors to the parameters at every complex point of the resolution. -/
def nativeDiscMarkingPointkltordersContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ),
    ∀ sM : M ⟶ Sℂ, p₀ ≫ sX = sM → (∀ y, P y ≫ sM = 𝟙 _) →
    (∀ x : M, ∀ a : X.presheaf.stalk (p₀ x),
      e (algebraMap (X.presheaf.stalk (p₀ x)) X.functionField a) =
        algebraMap (M.presheaf.stalk x) M.functionField (p₀.stalkMap x a)) →
    nativeDiscPointDiffBasis sM →
    nativeDiscPointDivisorParameters sM z (Module.finrank ℂ F) →
    nativeDiscPointKltOrders n i p₀ e F z α sX rV χ T H K Φ →
    nativeDiscPointLocalWeights n i p₀ e F P z α sX rV χ T H K Φ

open private transition_order from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdivisor
open private canonical_ratio_ord from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield

private lemma ord_generator {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {K : Type} [Field K] (e : K ≃+* M.functionField) (x : M) (hx : Order.coheight x = 1)
    {A : Type} (D : A → K) (v : K) (t : A) (ht : D t = v)
    (h : ∀ u, ∃ a : M.presheaf.stalk x,
      D u = e.symm (algebraMap (M.presheaf.stalk x) M.functionField a) * v)
    (g : M.functionField) (hg : g ≠ 0)
    (hspan : Submodule.span (M.presheaf.stalk x) (Set.range fun u => e (D u)) =
      Submodule.span (M.presheaf.stalk x) {g}) :
    Scheme.ord (X := M) (e v⁻¹) x = Scheme.ord (X := M) g⁻¹ x := by
  have hs : Submodule.span (M.presheaf.stalk x) {e v} =
      Submodule.span (M.presheaf.stalk x) {g} := by
    rw [← hspan]
    apply le_antisymm
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨t, congrArg e ht⟩
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    obtain ⟨a, ha⟩ := h u
    apply Submodule.mem_span_singleton.mpr
    refine ⟨a, ?_⟩
    change a • e v = e (D u)
    rw [ha, map_mul, RingEquiv.apply_symm_apply, Algebra.smul_def]
  obtain ⟨u, hu⟩ := Submodule.span_singleton_eq_span_singleton.mp hs
  have : Ring.KrullDimLE 1 (M.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hn := (u.isUnit.map (algebraMap (M.presheaf.stalk x) M.functionField)).ne_zero
  have ho := (Scheme.ord_eq_iff (X := M) hx hn (n := 0)).mpr (Ring.ordFrac_of_isUnit u.isUnit)
  change u.val • e v = g at hu
  rw [Algebra.smul_def] at hu
  have hInv : e v⁻¹ = algebraMap (M.presheaf.stalk x) M.functionField u.val * g⁻¹ := by
    rw [map_inv₀, ← hu, mul_inv, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  rw [hInv, Scheme.ord_mul hn (inv_ne_zero hg), ho, zero_add]

/-- Compute the orders of the same rational ratio at the original divisors,
using the specialized resolution parameters to generate the differential module. -/
theorem native_disc_marking_pointkltorders : nativeDiscMarkingPointkltordersContract := by
  classical
  intro M _ _ X _ n i p₀ e F _ _ _ Y P δ _ z α sX V _ _ _ rV χ T H K Φ sM hs hP he hdb hpar h
  obtain ⟨Q, E, ℓ, U, d, C, a, S, hc, hlocal, hℓ, hd, ht, hreg, hcenter, hdiv⟩ := h
  refine ⟨Q, E, ℓ, U, d, C, a, S, hc, hlocal, hℓ, hd, ht, hreg, hcenter, ?_⟩
  intro y
  let m := P y (IsLocalRing.closedPoint ℂ)
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  let p : ptsℂ sM := ⟨P y, hP y⟩
  obtain ⟨t, -, hmax, -⟩ := hpar p
  have hscalar (c : ℂ) : e.symm (algebraMap (M.presheaf.stalk m) M.functionField
      (M.presheaf.germ ⊤ m trivial (nativeDiscPointScalars sM c))) =
      algebraMap ℂ X.functionField c := by
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    have : Nonempty (⊤ : X.Opens) := ⟨⟨p₀ m, trivial⟩⟩
    have h₀ := he m (X.presheaf.germ ⊤ (p₀ m) trivial (nativeDiscPointScalars sX c))
    rw [X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := p₀ m) trivial
      (nativeDiscPointScalars sX c),
      p₀.germ_stalkMap_apply ⊤ m trivial (nativeDiscPointScalars sX c)] at h₀
    have ha : nativeDiscPointScalars sM c = p₀.appTop (nativeDiscPointScalars sX c) := by
      rw [← hs]
      unfold nativeDiscPointScalars
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [ha]
    exact h₀.symm
  obtain ⟨hn, hgen⟩ := hdb e.symm p hscalar (Module.finrank ℂ F) Q t hmax
  refine ⟨t, hmax, inv_ne_zero hn, ?_⟩
  intro x hx hx'
  obtain ⟨g, hg, hspan, hord⟩ := hdiv x hx'
  obtain ⟨hg₁, hmul⟩ := hgen x hx
  let Δ := fun (x : M) (u : Fin (Module.finrank ℂ F) → M.presheaf.stalk x) =>
    Q.det fun l => KaehlerDifferential.D ℂ X.functionField
      (e.symm (algebraMap (M.presheaf.stalk x) M.functionField (u l)))
  have hj := ord_generator e x hx' (Δ x) (Δ m t)
    (fun j => M.presheaf.stalkSpecializes hx (t j)) hg₁ hmul g hg hspan
  have hxu : p₀ x ∈ U (p₀ m) := (hx.map p₀.continuous).mem_open (U (p₀ m)).isOpen (hd _).1
  obtain ⟨b, hb, hdb'⟩ := ht _ _ hxu
  have htr : Scheme.ord (X := M) (e (d (p₀ m))) x = Scheme.ord (X := M) (e (d (p₀ x))) x :=
    transition_order p₀ e.toRingHom he x hx' _ _ (hd _).2 b hb hdb'
  refine (canonical_ratio_ord e x (f := (Δ m t)⁻¹) (inv_ne_zero hn) (hd (p₀ m)).2 ℓ).trans ?_
  rw [hj, htr, hord, add_sub_cancel_left]

end DifferentialGeometry.PDE.RicciFlow
end
