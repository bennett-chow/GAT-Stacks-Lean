/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltorders
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # The regular pluricanonical coefficient from normality -/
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

/-- Use the Cartier multiple of the canonical divisor on the normal source.
The physical scalar equation is tested on a centered set of parameters
whenever the specified coefficient is a unit. No such unit is supplied. -/
def nativeDiscPointKltUnit {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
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
      ∀ u : X.presheaf.stalk (zV v), IsUnit u →
        algebraMap (X.presheaf.stalk (zV v)) X.functionField u = R t ^ ℓ / d (zV v) →
        let σ := nativeDiscPointEvaluation (rV v) u
        let μ := C * (‖σ * A E ^ ℓ‖ ^ 2 / S (zV v) (rV v)) ^ (1 / (ℓ : ℝ))
        let eR := complexRealBasis E
        ∀ r ∈ Ioo 0 T,
          let f := fun y => (1 - r / T) * H v y + r / T * K v y + Φ r y
          let G := Matrix.of fun i j => localDdc f v (eR i) (J v (eR j))
          ∃ w : ℝ, HasDerivAt (fun t => Φ t v) w r ∧
            μ * Real.exp (w / 2) = ((Module.finrank ℂ F).factorial : ℝ) * Real.sqrt G.det) ∧
    (∀ x : X, Order.coheight x = 1 →
      let A := X.presheaf.stalk x
      let δx := fun u : I → A => Q.det fun l => KaehlerDifferential.D ℂ X.functionField
        (algebraMap A X.functionField (u l))
      ∃ g : X.functionField, g ≠ 0 ∧
        Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
        (ℓ : ℝ) * Scheme.ord (X := X) g⁻¹ x = (Scheme.ord (X := X) (d x) x : ℝ)) ∧
  ∀ x : M, Order.coheight x = 1 →
    let A := M.presheaf.stalk x
    let δx := fun u : I → A => e (Q.det fun l => KaehlerDifferential.D ℂ X.functionField
      (e.symm (algebraMap A M.functionField (u l))))
    ∃ g : M.functionField, g ≠ 0 ∧
      Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
      (ℓ : ℝ) * Scheme.ord (X := M) g⁻¹ x =
        (Scheme.ord (X := M) (e (d (p₀ x))) x : ℝ) +
          ℓ * ∑ j, Set.indicator {z j} (fun _ => α j) x

/-- Recover the actual regular units for the very same scalar equation. -/
def nativeDiscMarkingPointkltunitContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ),
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ v, rV v ≫ sX = 𝟙 _) → nativeDiscPointDiffBasis sX →
    nativeDiscPointKltUnit n i p₀ e F z α sX rV χ T H K Φ →
    nativeDiscPointKltOrders n i p₀ e F z α sX rV χ T H K Φ

open private ord_generator from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltorders
open private orders_avoid orders_finite from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointorders
open private chart_normal unit_of_no_divisor quotient_ord from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcartier

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

private lemma local_unit [CompactSpace X]
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (m : X) (f : X.functionField) (hf : f ≠ 0)
    (ho : ∀ x : X, x ⤳ m → Order.coheight x = 1 → Scheme.ord (X := X) f x = 0) :
    ∃ u : X.presheaf.stalk m, IsUnit u ∧
      algebraMap (X.presheaf.stalk m) X.functionField u = f := by
  obtain ⟨W, hw, havoid⟩ := orders_avoid m _ (orders_finite f hf)
  obtain ⟨U, hu, hm, hle⟩ := exists_isAffineOpen_mem_and_subset hw
  have : Nonempty U := ⟨⟨m, hm⟩⟩
  have : IsIntegrallyClosed Γ(X, U) := chart_normal X U hu (fun x _ => hn x)
  have h (x : X) (hx : x ∈ U) (hc : Order.coheight x = 1) : Scheme.ord (X := X) f x = 0 := by
    by_contra he
    exact he (ho x (havoid x (hle hx) he) hc)
  obtain ⟨a, ha, heq⟩ := unit_of_no_divisor hu f hf h
  exact ⟨_, ha.map (X.presheaf.germ U m hm).hom,
    (X.algebraMap_germ_eq_germToFunctionField hm a).trans heq⟩

private lemma local_order (x : X) (hx : Order.coheight x = 1)
    (a : X.presheaf.stalk x) (ha : IsUnit a) (d g : X.functionField) (hg : g ≠ 0)
    (hd : d = algebraMap (X.presheaf.stalk x) X.functionField a * g) :
    Scheme.ord (X := X) d x = Scheme.ord (X := X) g x := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hn := (ha.map (algebraMap (X.presheaf.stalk x) X.functionField)).ne_zero
  have h₀ := (Scheme.ord_eq_iff (X := X) hx hn (n := 0)).mpr (Ring.ordFrac_of_isUnit ha)
  rw [hd, Scheme.ord_mul hn hg, h₀, zero_add]

/-- Apply the height-one criterion to the same local ratio evaluated in
the scalar equation, with no isomorphism condition on the resolution here. -/
theorem native_disc_marking_pointkltunit : nativeDiscMarkingPointkltunitContract := by
  classical
  intro M _ _ X _ _ _ n i p₀ e F _ _ _ δ _ z α sX V _ _ _ rV χ T H K Φ hnorm hr hdb h
  obtain ⟨Q, E, ℓ, U, d, C, a, S, hc, hlocal, hℓ, hd, ht, hreg, hcenter, hX, hdiv⟩ := h
  refine ⟨Q, E, ℓ, U, d, C, a, S, hc, hlocal, hℓ, hd, ht, hreg, ?_, hdiv⟩
  intro v
  obtain ⟨W, hw, s, ψ, hmax, hψ, hμ⟩ := hcenter v
  refine ⟨W, hw, s, ψ, hmax, hψ, ?_⟩
  let p : ptsℂ sX := ⟨rV v, hr v⟩
  let m := rV v (IsLocalRing.closedPoint ℂ)
  let t := fun i => X.presheaf.germ W m hw (s i)
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  let Δ := fun (x : X) (u : Fin (Module.finrank ℂ F) → X.presheaf.stalk x) =>
    Q.det fun l => KaehlerDifferential.D ℂ X.functionField
      (algebraMap (X.presheaf.stalk x) X.functionField (u l))
  let ι := RingEquiv.refl X.functionField
  have hscalar (c : ℂ) : algebraMap (X.presheaf.stalk m) X.functionField
      (X.presheaf.germ ⊤ m trivial (nativeDiscPointScalars sX c)) =
      algebraMap ℂ X.functionField c := by
    have : Nonempty (⊤ : X.Opens) := ⟨⟨m, trivial⟩⟩
    exact X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := m) trivial
      (nativeDiscPointScalars sX c)
  obtain ⟨hn, hgen⟩ := hdb ι p hscalar (Module.finrank ℂ F) Q t hmax
  have hf : (Δ m t)⁻¹ ≠ 0 := inv_ne_zero hn
  have hzero (x : X) (hx : x ⤳ m) (hx' : Order.coheight x = 1) :
      Scheme.ord (X := X) ((Δ m t)⁻¹ ^ ℓ / d m) x = 0 := by
    obtain ⟨g, hg, hspan, hord⟩ := hX x hx'
    obtain ⟨hg₁, hmul⟩ := hgen x hx
    have hj : Scheme.ord (X := X) (Δ m t)⁻¹ x = Scheme.ord (X := X) g⁻¹ x :=
      ord_generator ι x hx' (Δ x) (Δ m t)
        (fun j => X.presheaf.stalkSpecializes hx (t j)) hg₁ hmul g hg hspan
    obtain ⟨b, hb, htr⟩ := ht m x (hx.mem_open (U m).isOpen (hd m).1)
    apply quotient_ord _ _ hf (hd m).2
    rw [hj, local_order x hx' b hb _ _ (hd x).2 htr]
    exact_mod_cast hord
  obtain ⟨u, hu, heq⟩ := local_unit hnorm m _ (div_ne_zero (pow_ne_zero ℓ hf) (hd m).2) hzero
  exact ⟨u, hu, heq, hμ u hu heq⟩

end DifferentialGeometry.PDE.RicciFlow
end
