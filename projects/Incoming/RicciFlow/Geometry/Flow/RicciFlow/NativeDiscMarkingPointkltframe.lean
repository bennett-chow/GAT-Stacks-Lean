/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltminors
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltunit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltprimitives
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # One actual local frame in the original scalar gauge -/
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

/-- Test the uncorrected flow in one nonsingular tuple of regular functions
at each point, with one actual unit in any Cartier chart at that point.
The frame and unit are fixed before all positive proper times. -/
def nativeDiscPointKltFrame {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (φ : ℝ → V → ℝ)
    (A₀ B₀ : (Sℂ ⟶ X) → ℝ) : Prop :=
  let A := A₀ ∘ rV
  let B := B₀ ∘ rV
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × V => φ p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |φ t x| ≤ C) ∧
  let f := fun t x y => (1 - t / T) * (H x y - A y) +
    t / T * (K x y - (A y + T * B y)) + φ t y
  (∀ t ∈ Ioo 0 T, ∀ x : V, ∀ u : TangentSpace 𝓘(ℝ, F) x, u ≠ 0 →
    0 < localDdc (f t x) x u (J x u)) ∧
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
        ∃ h g₀ f : (Fin (n + 1) → ℂ) → ℝ, ∀ᶠ w in 𝓝 (Z (a j) g),
          ContDiffAt ℝ ∞ h w ∧ ContDiffAt ℝ ∞ g₀ w ∧ ContDiffAt ℝ ∞ f w ∧
          ∀ g', g' ≫ sX = 𝟙 _ → zX g' ∈ U j → Z (a j) g' = w →
            h w = S j g' ∧ g₀ w = A₀ g' ∧ f w = B₀ g') ∧
    0 < ℓ ∧
    (∀ j, j ∈ U j ∧ d j ≠ 0) ∧
    (∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) ∧
    (∀ v, ∃ j, zV v ∈ U j ∧
      ∀ u w : TangentSpace 𝓘(ℝ, F) v, χ v ![u, w] =
        (-2 / (ℓ : ℝ)) * localDdc (fun v' => Real.log (S j (rV v'))) v u w +
          localDdc B v u w) ∧
    (∀ j v, zV v ∈ U j →
      ∃ a : X.presheaf.stalk (zV v), IsUnit a ∧
        d j = algebraMap (X.presheaf.stalk (zV v)) X.functionField a * d (zV v) ∧
        S (zV v) (rV v) = ‖nativeDiscPointEvaluation (rV v) a‖ ^ 2 * S j (rV v)) ∧
    (∀ v, ∃ (W : X.Opens) (hW : zV v ∈ W) (s : I → Γ(X, W)) (ψ : V → I → ℂ),
      let g := fun i => X.presheaf.germ W (zV v) hW (s i)
      (∀ᶠ v' in 𝓝 v, ∃ hv : zV v' ∈ W, ∀ l, ψ v' l =
        nativeDiscPointEvaluation (rV v') (X.presheaf.germ W (zV v') hv (s l))) ∧
      let A := (Pi.basisFun ℂ I).det.compLinearMap
        (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ v : F →L[ℂ] (I → ℂ)).toLinearMap
      let t := fun i => algebraMap (X.presheaf.stalk (zV v)) X.functionField (g i)
      A E ≠ 0 ∧ ∃ j, zV v ∈ U j ∧
      ∃ u : X.presheaf.stalk (zV v), IsUnit u ∧
        algebraMap (X.presheaf.stalk (zV v)) X.functionField u = R t ^ ℓ / d j ∧
        let σ := nativeDiscPointEvaluation (rV v) u
        let μ := C * (‖σ * A E ^ ℓ‖ ^ 2 / S j (rV v)) ^ (1 / (ℓ : ℝ))
        let eR := complexRealBasis E
        ∀ r ∈ Ioo 0 T,
          let G := Matrix.of fun i j => localDdc (f r v) v (eR i) (J v (eR j))
          ∃ w : ℝ, HasDerivAt (fun t => φ t v) w r ∧
            μ * Real.exp (w / 2) =
              ((Module.finrank ℂ F).factorial : ℝ) * Real.sqrt G.det) ∧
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

/-- Recover the actual frame coefficient from the codimension-one orders.
The same physical equation then holds in every nonsingular projective minor. -/
def nativeDiscMarkingPointkltframeContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (φ : ℝ → V → ℝ)
    (A₀ B₀ : (Sℂ ⟶ X) → ℝ),
    IsProper sX → (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    (∀ v, rV v ≫ sX = 𝟙 _) →
    (∀ v, IsRegularLocalRing (X.presheaf.stalk (rV v (IsLocalRing.closedPoint ℂ)))) →
    nativeDiscPointHeight sX (Module.finrank ℂ F) →
    nativeDiscPointCompatible n i F rV → nativeDiscPointStalkJets sX F rV →
    (nativeDiscPointKltFrame n i p₀ e F z α sX rV χ T H K φ A₀ B₀ ↔
      nativeDiscPointKltPrimitives n i p₀ e F z α sX rV χ T H K φ A₀ B₀)

open private local_unit local_order from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltunit
open private ord_generator from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltorders
open private quotient_ord from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcartier
open private centered_generators patch_weight from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltcoordinates
open private minor_at from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltminors

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

private lemma frame_unit (sX : X ⟶ Sℂ) [IsProper sX]
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (p : ptsℂ sX) (n : ℕ) (ℓ : ℕ) (U : X → X.Opens) (d : X → X.functionField)
    (hd : ∀ j, j ∈ U j ∧ d j ≠ 0)
    (ht : ∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) :
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp
        (nativeDiscPointScalars sX)).toAlgebra
    ∀ Q : Module.Basis (Fin n) X.functionField (KaehlerDifferential ℂ X.functionField),
    let Δ := fun (x : X) (u : Fin n → X.presheaf.stalk x) =>
      Q.det fun l => KaehlerDifferential.D ℂ X.functionField
        (algebraMap (X.presheaf.stalk x) X.functionField (u l))
    (∀ x : X, Order.coheight x = 1 →
      let A := X.presheaf.stalk x
      ∃ g : X.functionField, g ≠ 0 ∧
        Submodule.span A (Set.range (Δ x)) = Submodule.span A {g} ∧
        (ℓ : ℝ) * Scheme.ord (X := X) g⁻¹ x = (Scheme.ord (X := X) (d x) x : ℝ)) →
    let m := p.val (IsLocalRing.closedPoint ℂ)
    ∀ t : Fin n → X.presheaf.stalk m,
      IsLocalRing.maximalIdeal (X.presheaf.stalk m) = Ideal.span (Set.range t) →
      ∃ u : X.presheaf.stalk m, IsUnit u ∧
        algebraMap (X.presheaf.stalk m) X.functionField u = (Δ m t)⁻¹ ^ ℓ / d m := by
  intro Q Δ hX m t hmax
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  have hdb : nativeDiscPointDiffBasis sX := native_disc_marking_pointdiffbasis sX
  let ι := RingEquiv.refl X.functionField
  have hscalar (c : ℂ) : algebraMap (X.presheaf.stalk m) X.functionField
      (X.presheaf.germ ⊤ m trivial (nativeDiscPointScalars sX c)) =
      algebraMap ℂ X.functionField c := by
    have : Nonempty (⊤ : X.Opens) := ⟨⟨m, trivial⟩⟩
    exact X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := m) trivial
      (nativeDiscPointScalars sX c)
  obtain ⟨hn, hgen⟩ := hdb ι p hscalar n Q t hmax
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
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  exact local_unit hnorm m _ (div_ne_zero (pow_ne_zero ℓ hf) (hd m).2) hzero

private def frameValue {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] (sX : X ⟶ Sℂ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    (rV : V → (Sℂ ⟶ X)) (ℓ : ℕ) (U : X → X.Opens) (d : X → X.functionField)
    (S : X → (Sℂ ⟶ X) → ℝ) : Prop :=
    let I := Fin (Module.finrank ℂ F)
    let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
    letI : Algebra ℂ X.functionField :=
      ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp
        (nativeDiscPointScalars sX)).toAlgebra
    ∀ (Q : Module.Basis I X.functionField (KaehlerDifferential ℂ X.functionField))
      (E : Module.Basis I ℂ F),
    (∀ j v, zV v ∈ U j →
      ∃ a : X.presheaf.stalk (zV v), IsUnit a ∧
        d j = algebraMap (X.presheaf.stalk (zV v)) X.functionField a * d (zV v) ∧
        S (zV v) (rV v) = ‖nativeDiscPointEvaluation (rV v) a‖ ^ 2 * S j (rV v)) →
    (∀ x : X, Order.coheight x = 1 →
      let A := X.presheaf.stalk x
      let δx := fun u : I → A => Q.det fun l => KaehlerDifferential.D ℂ X.functionField
        (algebraMap A X.functionField (u l))
      ∃ g : X.functionField, g ≠ 0 ∧
        Submodule.span A (Set.range δx) = Submodule.span A {g} ∧
        (ℓ : ℝ) * Scheme.ord (X := X) g⁻¹ x = (Scheme.ord (X := X) (d x) x : ℝ)) →
    ∀ v, ∃ R : ℝ, ∀ (W : X.Opens) (hW : zV v ∈ W) (s : I → Γ(X, W)) (ψ : V → I → ℂ),
      (∀ᶠ v' in 𝓝 v, ∃ hv : zV v' ∈ W, ∀ l, ψ v' l =
        nativeDiscPointEvaluation (rV v') (X.presheaf.germ W (zV v') hv (s l))) →
      let Jdet := ((Pi.basisFun ℂ I).det.compLinearMap
        (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ v : F →L[ℂ] (I → ℂ)).toLinearMap) E
      let A := X.presheaf.stalk (zV v)
      let t := fun l : I => algebraMap A X.functionField (X.presheaf.germ W (zV v) hW (s l))
      let Δ := Q.det fun l => KaehlerDifferential.D ℂ X.functionField (t l)
      Jdet ≠ 0 → ∀ j, zV v ∈ U j →
        (∃ w : A, IsUnit w ∧ algebraMap A X.functionField w = Δ⁻¹ ^ ℓ / d j) ∧
        ∀ w : A, algebraMap A X.functionField w = Δ⁻¹ ^ ℓ / d j →
          ‖nativeDiscPointEvaluation (rV v) w * Jdet ^ ℓ‖ ^ 2 / S j (rV v) = R

private lemma frame_value {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (sX : X ⟶ Sℂ) [IsProper sX]
    (hnorm : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    (rV : V → (Sℂ ⟶ X)) (hr : ∀ v, rV v ≫ sX = 𝟙 _)
    (hreg : ∀ v, IsRegularLocalRing (X.presheaf.stalk (rV v (IsLocalRing.closedPoint ℂ))))
    (hdim : nativeDiscPointHeight sX (Module.finrank ℂ F))
    (hjet : nativeDiscPointStalkJets sX F rV)
    (ℓ : ℕ) (U : X → X.Opens) (d : X → X.functionField) (S : X → (Sℂ ⟶ X) → ℝ)
    (hd : ∀ j, j ∈ U j ∧ d j ≠ 0)
    (ht : ∀ j, ∀ x ∈ U j, ∃ a : X.presheaf.stalk x, IsUnit a ∧
      d j = algebraMap (X.presheaf.stalk x) X.functionField a * d x) :
    frameValue (F := F) sX rV ℓ U d S := by
  unfold frameValue
  classical
  intro I zV Q E hp hX v
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  let p : ptsℂ sX := ⟨rV v, hr v⟩
  let m := zV v
  let A := X.presheaf.stalk m
  let ε := nativeDiscPointEvaluation (rV v)
  obtain ⟨W₀, h₀, s₀, hmax⟩ := centered_generators sX hdim (rV v) (hr v) (hreg v)
  let t : I → A := fun i => X.presheaf.germ W₀ m h₀ (s₀ i)
  obtain ⟨u, hu, heq⟩ := frame_unit sX hnorm p (Module.finrank ℂ F) ℓ U d hd ht Q hX t hmax
  obtain ⟨D, hsum, hmul, hcst, -, hcoll⟩ := hjet v
  let f : I → A → ℂ := fun j r => D r (E j)
  let J₀ := (Matrix.of fun i j => f j (t i)).det
  refine ⟨‖ε u * J₀ ^ ℓ‖ ^ 2 / S m (rV v), ?_⟩
  intro W hW s ψ hψ Jdet _ _ _ hn j hj
  obtain ⟨b, hb, htr, hwt⟩ := hp j v hj
  let t' : I → A := fun l => X.presheaf.germ W m hW (s l)
  have hj : nativeDiscPointJacRatio sX := native_disc_marking_pointjacratio sX
  obtain ⟨_, -, htest⟩ := hj p (Module.finrank ℂ F) Q t hmax t'
  have hadd (j : I) (v w : A) : f j (v + w) = f j v + f j w :=
    DFunLike.congr_fun (hsum v w) (E j)
  have hprod (j : I) (v w : A) : f j (v * w) = ε v * f j w + ε w * f j v :=
    DFunLike.congr_fun (hmul v w) (E j)
  have ha := htest f hadd hprod (fun j z => DFunLike.congr_fun (hcst z) (E j))
  have hJ : Jdet = (Matrix.of fun i j => f j (t' i)).det := hcoll _ W hW s ψ hψ E
  obtain ⟨-, -, hchange⟩ := ha.2 (fun he => hn (hJ.trans he))
  obtain ⟨w, hw, hw', he⟩ := hchange ℓ (d m) b u hb hu heq
  rw [← htr] at hw' he
  refine ⟨⟨w, hw, hw'⟩, ?_⟩
  intro w' h'
  erw [hJ]
  exact (patch_weight (hb.map ε) (he w' h') hwt).symm

/-- Compare both coordinate systems with one fixed normalized top form
at the same point. In the reverse direction choose a genuine independent
minor of the given projective immersion and realize its local coefficient. -/
theorem native_disc_marking_pointkltframe : nativeDiscMarkingPointkltframeContract := by
  classical
  intro M _ _ X _ _ n i p₀ e F _ _ _ δ _ z α sX V _ _ _ rV χ T H K φ A₀ B₀
    hx hnorm hr hreg hdim hcomp hjet
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (nativeDiscPointScalars sX)).toAlgebra
  let zV := fun v => rV v (IsLocalRing.closedPoint ℂ)
  let ev := fun v => nativeDiscPointEvaluation (rV v)
  let Y₀ : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hY : ∀ k, Y₀ k ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  have hsec := hcomp.1
  have himm := hcomp.2.1
  let I := Fin (Module.finrank ℂ F)
  let W := fun b => Proj.basicOpen (gradeℂ n) (Y₀ b)
  let s := fun b l => i.app (W b) (Proj.awayToSection (gradeℂ n) (Y₀ b)
    (Away.isLocalizationElem (hY b) (hY l)))
  let Z := fun b y l => nativeDiscPatchEval (gradeℂ n) i zV ev (Y₀ b)
    (Away.isLocalizationElem (hY b) (hY l)) y
  have he (b l) (y : V) (hy : zV y ∈ i ⁻¹ᵁ W b) : Z b y l =
      ev y (X.presheaf.germ (i ⁻¹ᵁ W b) (zV y) hy (s b l)) := by
    change i (zV y) ∈ Proj.basicOpen (gradeℂ n) (Y₀ b) at hy
    exact dite_eq_left hy
  have hv (v : V) (b) (hb : zV v ∈ i ⁻¹ᵁ W b) (k : I → Fin (n + 1)) :
      ∀ᶠ y in 𝓝 v, ∃ hy : zV y ∈ i ⁻¹ᵁ W b, ∀ l, Z b y (k l) =
        ev y (X.presheaf.germ (i ⁻¹ᵁ W b) (zV y) hy (s b (k l))) := by
    filter_upwards [hsec.1.1.continuousAt.eventually ((i ⁻¹ᵁ W b).isOpen.eventually_mem hb)]
      with y hy
    exact ⟨hy, fun l => he b (k l) y hy⟩
  constructor
  · rintro ⟨hφ, hslab, hpos, Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht,
      hχ, hu, hμ, hX, hdiv⟩
    refine ⟨hφ, hslab, hpos, Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht,
      hχ, hu, ?_, hX, hdiv⟩
    intro v b hb k _ _ _ _ _ _ hnon u _ heq
    obtain ⟨R, hR⟩ := frame_value sX hnorm rV hr hreg hdim hjet ℓ U d S hd ht Q E hu hX v
    obtain ⟨O, ho, l, ψ, hψ, hn, j, hj, w, _, hw, htest⟩ := hμ v
    have hm := (hR O ho l ψ hψ hn j hj).2 w hw
    have hn' := (hR (i ⁻¹ᵁ W b) hb (s b ∘ k) (fun y l => Z b y (k l))
      (hv v b hb k) hnon (zV v) (hd _).1).2 u heq
    dsimp only
    intro t ht'
    obtain ⟨v₀, hv₀, hv₁⟩ := htest t ht'
    refine ⟨v₀, hv₀, ?_⟩
    erw [hn'.trans hm.symm]
    exact hv₁
  rintro ⟨hφ, hslab, hpos, Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht,
    hχ, hu, hμ, hX, hdiv⟩
  refine ⟨hφ, hslab, hpos, Q, E, ℓ, U, d, C, a, S, hc, hl, hℓ, hd, ht,
    hχ, hu, ?_, hX, hdiv⟩
  intro v
  obtain ⟨R, hR⟩ := frame_value sX hnorm rV hr hreg hdim hjet ℓ U d S hd ht Q E hu hX v
  obtain ⟨b, hb, hi⟩ := himm v
  have h : zV v ∈ i ⁻¹ᵁ W b := by
    have h₀ : zV ((chartAt F v).symm (chartAt F v v)) ∈ i ⁻¹ᵁ W b := hb.1.self_of_nhds
    rwa [(chartAt F v).left_inv (mem_chart_source F v)] at h₀
  have hm : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin (n + 1) → ℂ) ∞ (Z b) v :=
    contMDiffAt_pi_space.mpr fun l => hsec.2 _ v h (s b l) (fun y => Z b y l)
      (Eventually.of_forall (he b l))
  obtain ⟨k, hk⟩ := minor_at E v (Z b) hm hi
  obtain ⟨w, hw, heq⟩ := (hR (i ⁻¹ᵁ W b) h (s b ∘ k) (fun y l => Z b y (k l))
    (hv v b h k) hk (zV v) (hd _).1).1
  exact ⟨i ⁻¹ᵁ W b, h, s b ∘ k, (fun y l => Z b y (k l)), hv v b h k, hk,
    zV v, (hd _).1, w, hw, heq, hμ v b h k hk w hw heq⟩

end DifferentialGeometry.PDE.RicciFlow
end
