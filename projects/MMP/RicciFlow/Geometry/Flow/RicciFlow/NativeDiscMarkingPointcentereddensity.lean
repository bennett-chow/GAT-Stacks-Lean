/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalkjets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Density tests from one centered system of parameters -/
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

open Classical in
/-- Use one represented system of parameters at each regular point and the
squared Hermitian transition rule. Use the same weights and local equations
in the curvature and resolution calculations. -/
def nativeDiscPointCenteredDensity {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (D : ℝ → V → ℝ) : Prop :=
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
        ∀ r ∈ Ioo 0 T, D r v = C * (‖σ * A E ^ ℓ‖ ^ 2 / S (zV v) (rV v)) ^ (1 / (ℓ : ℝ))) ∧
  ∀ p : Y, ∃ b : I → M.presheaf.stalk (m p),
    let t := fun i => e.symm (algebraMap (M.presheaf.stalk (m p)) M.functionField (b i))
    IsLocalRing.maximalIdeal (M.presheaf.stalk (m p)) = Ideal.span (Set.range b) ∧
    R t ≠ 0 ∧ ∀ x : M, x ⤳ m p → Order.coheight x = 1 →
      (Scheme.ord (X := M) (e (R t ^ ℓ / d (p₀ (m p)))) x : ℝ) =
        ℓ * ∑ i, Set.indicator {z i} (fun _ => α i) x

/-- Recover every analytic coordinate test without changing the resolution data. -/
def nativeDiscMarkingPointcentereddensityContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M]
    {X : Scheme.{0}} [IsIntegral X] (p₀ : M ⟶ X)
    (e : X.functionField ≃+* M.functionField)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*}
    (P : Y → (Spec (CommRingCat.of ℂ) ⟶ M))
    {δ : Type*} [Fintype δ] (z : δ → M) (α : δ → ℝ)
    (sX : X ⟶ Spec (CommRingCat.of ℂ))
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (rV : V → (Spec (CommRingCat.of ℂ) ⟶ X))
    (χ : Form F V 2) (T : ℝ) (D : ℝ → V → ℝ),
    (∀ v, rV v ≫ sX = 𝟙 _) → nativeDiscPointJacRatio sX → nativeDiscPointStalkJets sX F rV →
    nativeDiscPointCenteredDensity p₀ e F P z α sX rV χ T D →
    nativeDiscPointDensityTests p₀ e F P z α sX rV χ T D

private lemma cancel_weight {a x y : ℂ} {s t : ℝ} (ha : IsUnit a)
    (hx : x = a * y) (hs : s = ‖a‖ ^ 2 * t) :
    ‖x‖ ^ 2 / s = ‖y‖ ^ 2 / t := by
  rw [hx, norm_mul, mul_pow, hs, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr
    (isUnit_iff_ne_zero.mp ha)))]

/-- The analytic determinant, the canonical coefficient and the Hermitian
transition combine to give the same density at each proper clock. -/
theorem native_disc_marking_pointcentereddensity :
    nativeDiscMarkingPointcentereddensityContract := by
  classical
  intro M _ _ X _ p₀ e F _ _ _ Y P δ _ z α sX V _ _ _ rV χ T D hr hJ hj h
  obtain ⟨Q, E, ℓ, U, d, C, N, b, B, hc, hB, hℓ, hd, ht, hreg, hcenter, hloc⟩ := h
  refine ⟨Q, E, ℓ, U, d, C, N, b, B, hc, hB, hℓ, hd, ht, ?_, hloc⟩
  intro j v hv
  obtain ⟨hg, a, ha, had, hS⟩ := hreg j v hv
  refine ⟨hg, ?_⟩
  intro W hW s ψ hs A hA t u _hu he
  let x := rV v (IsLocalRing.closedPoint ℂ)
  let R := X.presheaf.stalk x
  let ε := nativeDiscPointEvaluation (rV v)
  let n := Module.finrank ℂ F
  obtain ⟨O, ho, k, φ, hk, hφ, w, hw, hew, hwD⟩ := hcenter v
  let g := fun i => X.presheaf.germ O x ho (k i)
  let g' := fun i => X.presheaf.germ W x hW (s i)
  obtain ⟨l, hl, hm, hz, -, hdet⟩ := hj v
  let f := fun (i : Fin n) (r : R) => l r (E i)
  let J := fun m : Fin n → R => (Matrix.of fun i j => f j (m i)).det
  have h₁ : A E = J g' := hdet n W hW s ψ hs E
  have hn : J g' ≠ 0 := h₁ ▸ (AlternatingMap.map_basis_ne_zero_iff E A).mpr hA
  obtain ⟨_, -, hh⟩ := hJ ⟨rV v, hr v⟩ n Q g hk g'
  have hl' (i v w) : f i (v + w) = f i v + f i w := by
    unfold f
    rw [hl]
    rfl
  have hm' (i v w) : f i (v * w) = ε v * f i w + ε w * f i v := by
    unfold f
    rw [hm]
    rfl
  obtain ⟨-, -, hh⟩ := (hh f hl' hm' (fun i z => by unfold f; rw [hz]; rfl)).2 hn
  obtain ⟨-, -, -, eq⟩ := hh ℓ (d x) a w ha hw hew
  rw [had] at he
  have hcomp : ε w * J g ^ ℓ = ε a * (ε u * J g' ^ ℓ) := eq u he
  intro σ r hrt
  refine (hwD r hrt).trans ?_
  have h₀ := hdet n O ho k φ hφ E
  have hz' := cancel_weight (ha.map ε) hcomp hS
  rw [h₀, h₁]
  exact congrArg (fun q : ℝ => C * q ^ (1 / (ℓ : ℝ))) hz'

end DifferentialGeometry.PDE.RicciFlow
end
