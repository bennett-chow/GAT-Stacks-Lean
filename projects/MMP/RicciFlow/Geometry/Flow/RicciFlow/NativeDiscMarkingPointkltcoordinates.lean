/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointkltunit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalkjets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Changing coordinates and Cartier patches in the scalar equation -/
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

/-- Test the physical equation in one local system of regular functions
with nonsingular analytic differential, in any Cartier patch at the point.
The sections need not be centered or generate a maximal ideal. -/
def nativeDiscPointKltCoordinates {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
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
      (∀ᶠ v' in 𝓝 v, ∃ hv : zV v' ∈ W, ∀ l, ψ v' l =
        nativeDiscPointEvaluation (rV v') (X.presheaf.germ W (zV v') hv (s l))) ∧
      let A := (Pi.basisFun ℂ I).det.compLinearMap
        (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, I → ℂ) ψ v : F →L[ℂ] (I → ℂ)).toLinearMap
      let t := fun i => algebraMap (X.presheaf.stalk (zV v)) X.functionField (g i)
      A E ≠ 0 ∧ ∃ j, zV v ∈ U j ∧
      ∀ u : X.presheaf.stalk (zV v), IsUnit u →
        algebraMap (X.presheaf.stalk (zV v)) X.functionField u = R t ^ ℓ / d j →
        let σ := nativeDiscPointEvaluation (rV v) u
        let μ := C * (‖σ * A E ^ ℓ‖ ^ 2 / S j (rV v)) ^ (1 / (ℓ : ℝ))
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

/-- Construct centered parameters on the regular source and prove the
coordinate and Hermitian invariance for the same physical equation. -/
def nativeDiscMarkingPointkltcoordinatesContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (n : ℕ) (i : X ⟶ Proj (gradeℂ n)) (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (H K : V → V → ℝ) (Φ : ℝ → V → ℝ),
    IsProper sX → (∀ v, rV v ≫ sX = 𝟙 _) →
    (∀ v, IsRegularLocalRing (X.presheaf.stalk (rV v (IsLocalRing.closedPoint ℂ)))) →
    nativeDiscPointHeight sX (Module.finrank ℂ F) →
    nativeDiscLocalValues (fun v => rV v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (rV v)) →
    nativeDiscPointJacRatio sX → nativeDiscPointStalkJets sX F rV →
    nativeDiscPointKltCoordinates n i p₀ e F z α sX rV χ T H K Φ →
    nativeDiscPointKltUnit n i p₀ e F z α sX rV χ T H K Φ

open private center_inter from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointparameters

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

private lemma centered_generators (s : X ⟶ Sℂ) [IsProper s] {n : ℕ}
    (hd : nativeDiscPointHeight s n) (p : Sℂ ⟶ X) (hp : p ≫ s = 𝟙 _)
    (hreg : IsRegularLocalRing (X.presheaf.stalk (p (IsLocalRing.closedPoint ℂ)))) :
    let m := p (IsLocalRing.closedPoint ℂ)
    ∃ (W : X.Opens) (h : m ∈ W) (t : Fin n → Γ(X, W)),
      IsLocalRing.maximalIdeal (X.presheaf.stalk m) =
        Ideal.span (Set.range fun i => X.presheaf.germ W m h (t i)) := by
  classical
  let m := p (IsLocalRing.closedPoint ℂ)
  have : IsClosedImmersion (p ≫ s) := by rw [hp]; infer_instance
  have := IsClosedImmersion.of_comp p s
  have hm : IsClosed {m} := by
    have h := (Scheme.Hom.isClosedEmbedding p).isClosedMap _
      (IsLocalRing.isClosed_singleton_closedPoint ℂ)
    have he : (p : Sℂ → X) '' {IsLocalRing.closedPoint ℂ} = {m} :=
      Set.image_singleton (f := (p : Sℂ → X))
    exact (congrArg IsClosed he).mp h
  have hdim := (native_disc_marking_pointheight s n hd).1 m hm
  let I := IsLocalRing.maximalIdeal (X.presheaf.stalk m)
  have hi : I.spanFinrank = n := by
    have hh : (I.spanFinrank : WithBot ℕ∞) = n :=
      ((isRegularLocalRing_iff _).mp hreg).trans hdim
    exact_mod_cast hh
  obtain ⟨B, hb, hB⟩ := (IsNoetherian.noetherian I).exists_span_finset_card_eq_spanFinrank
  let e := (Finset.equivFinOfCardEq (hb.trans hi)).symm
  let u := fun j => (e j).val
  have he : Set.range u = (B : Set (X.presheaf.stalk m)) := by
    ext a
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).property
    intro ha
    obtain ⟨j, hj⟩ := e.surjective ⟨a, ha⟩
    exact ⟨j, congrArg Subtype.val hj⟩
  choose W hw b hrep using fun j => X.presheaf.exists_germ_eq (u j)
  let V : X.Opens := ⨅ j, W j
  have hv : m ∈ V := center_inter W hw
  let t := fun j => X.presheaf.map (homOfLE (show V ≤ W j from iInf_le W j)).op (b j)
  have ht : (fun i => X.presheaf.germ V m hv (t i)) = u := by
    funext j
    exact (X.presheaf.germ_res_apply (homOfLE (iInf_le W j)) _ hv (b j)).trans (hrep j)
  refine ⟨V, hv, t, ?_⟩
  change I = Ideal.span (Set.range fun i => X.presheaf.germ V m hv (t i))
  rw [ht, he]
  exact hB.symm

private lemma patch_weight {x y a : ℂ} {u v : ℝ}
    (ha : IsUnit a) (hx : x = a * y) (hu : u = ‖a‖ ^ 2 * v) :
    ‖x‖ ^ 2 / u = ‖y‖ ^ 2 / v := by
  rw [hx, norm_mul, mul_pow, hu, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr
    ha.ne_zero))]

/-- The same determinant comparison controls the algebraic coefficient
and the analytic volume, including the transition between Cartier patches. -/
theorem native_disc_marking_pointkltcoordinates : nativeDiscMarkingPointkltcoordinatesContract := by
  classical
  intro M _ _ X _ _ n i p₀ e F _ _ _ δ _ z α sX V _ _ _ rV χ T H K Φ
    hx hr hreg hdim hval hj hjet h
  obtain ⟨Q, E, ℓ, U, d, C, a, S, hc, hlocal, hℓ, hd, ht, hpatch, hcenter, hX, hdiv⟩ := h
  refine ⟨Q, E, ℓ, U, d, C, a, S, hc, hlocal, hℓ, hd, ht, hpatch, ?_, hX, hdiv⟩
  intro v
  let p : ptsℂ sX := ⟨rV v, hr v⟩
  let m := rV v (IsLocalRing.closedPoint ℂ)
  let R := X.presheaf.stalk m
  let I := Fin (Module.finrank ℂ F)
  let ε := nativeDiscPointEvaluation (rV v)
  obtain ⟨W, hw, s, hmax⟩ := centered_generators sX hdim (rV v) (hr v) (hreg v)
  obtain ⟨g, -, hg⟩ := hval.2 W v hw
  let ψ : V → I → ℂ := fun y i => g y (s i)
  have hψ : ∀ᶠ y in 𝓝 v, ∃ hy : rV y (IsLocalRing.closedPoint ℂ) ∈ W, ∀ l,
      ψ y l = nativeDiscPointEvaluation (rV y)
        (X.presheaf.germ W (rV y (IsLocalRing.closedPoint ℂ)) hy (s l)) := by
    filter_upwards [hval.1.continuousAt.eventually (W.isOpen.eventually_mem hw)] with y hy
    exact ⟨hy, fun l => hg y hy (s l)⟩
  refine ⟨W, hw, s, ψ, hmax, hψ, ?_⟩
  intro _ _ u hu heq
  obtain ⟨W', hw', s', ψ', hψ', hnon, j, hv, hμ⟩ := hcenter v
  obtain ⟨-, b, hb, htr, hwt⟩ := hpatch j v hv
  obtain ⟨D, hsum, hmul, hcst, -, hcoll⟩ := hjet v
  let t : I → R := fun i => X.presheaf.germ W m hw (s i)
  let t' : I → R := fun i => X.presheaf.germ W' m hw' (s' i)
  let f : I → R → ℂ := fun j r => D r (E j)
  obtain ⟨_, -, htest⟩ := hj p (Module.finrank ℂ F) Q t hmax t'
  have hadd (j : I) (v w : R) : f j (v + w) = f j v + f j w :=
    DFunLike.congr_fun (hsum v w) (E j)
  have hprod (j : I) (v w : R) : f j (v * w) = ε v * f j w + ε w * f j v :=
    DFunLike.congr_fun (hmul v w) (E j)
  have ha := htest f hadd hprod (fun j z => DFunLike.congr_fun (hcst z) (E j))
  have hj₁ := hcoll _ W hw s ψ hψ E
  have hj₂ := hcoll _ W' hw' s' ψ' hψ' E
  obtain ⟨-, -, hchange⟩ := ha.2 (fun he => hnon (hj₂.trans he))
  obtain ⟨w, hw₁, hw₂, he⟩ := hchange ℓ (d m) b u hb hu heq
  have hdet := he w hw₂
  rw [← htr] at hw₂
  have hu' := hb.map ε
  have hwgt := patch_weight hu' hdet hwt
  dsimp only [f, t, t'] at hwgt
  rw [← hj₁, ← hj₂] at hwgt
  dsimp only
  intro r hr'
  obtain ⟨v₀, hv₀, hv₁⟩ := hμ w hw₁ hw₂ r hr'
  refine ⟨v₀, hv₀, ?_⟩
  rw [hwgt]
  exact hv₁

end DifferentialGeometry.PDE.RicciFlow
end
