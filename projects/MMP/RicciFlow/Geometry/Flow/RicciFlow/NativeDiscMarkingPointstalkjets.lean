/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointjacratio
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointheight
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcanonicalfield
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Holomorphic differentials of stalk elements at the actual complex point -/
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

/-- The differential of a stalk element is determined by local evaluation.
Its determinant on any represented tuple is the analytic determinant used
for the canonical density. -/
def nativeDiscPointStalkJets {X : Scheme.{0}} (s : X ⟶ Sℂ)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] (r : V → (Sℂ ⟶ X)) : Prop :=
  let z := fun v => r v (IsLocalRing.closedPoint ℂ)
  let ε := fun v => nativeDiscPointEvaluation (r v)
  ∀ v : V,
    let R := X.presheaf.stalk (z v)
    let c := (X.presheaf.germ ⊤ (z v) (by simp)).hom.comp (nativeDiscPointScalars s)
    ∃ d : R → F →L[ℂ] ℂ,
      (∀ a b, d (a + b) = d a + d b) ∧
      (∀ a b, d (a * b) = ε v a • d b + ε v b • d a) ∧
      (∀ w, d (c w) = 0) ∧
      (∀ (W : X.Opens) (hv : z v ∈ W) (a : Γ(X, W)) (g : V → ℂ),
        (∀ᶠ y in 𝓝 v, ∀ hy : z y ∈ W, g y = ε y (X.presheaf.germ W (z y) hy a)) →
          d (X.presheaf.germ W (z v) hv a) = mfderiv 𝓘(ℂ, F) 𝓘(ℂ) g v) ∧
      ∀ (n : ℕ) (W : X.Opens) (hv : z v ∈ W) (a : Fin n → Γ(X, W))
        (ψ : V → Fin n → ℂ),
        (∀ᶠ y in 𝓝 v, ∃ hy : z y ∈ W, ∀ i, ψ y i = ε y (X.presheaf.germ W (z y) hy (a i))) →
        let A := (Pi.basisFun ℂ (Fin n)).det.compLinearMap
          (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, Fin n → ℂ) ψ v : F →L[ℂ] (Fin n → ℂ)).toLinearMap
        ∀ E : Fin n → F, A E =
          (Matrix.of fun i j => d (X.presheaf.germ W (z v) hv (a i)) (E j)).det

/-- Construct the complex derivations from holomorphicity of local evaluations. -/
def nativeDiscMarkingPointstalkjetsContract : Prop :=
  ∀ {X : Scheme.{0}} (s : X ⟶ Sℂ)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (r : V → (Sℂ ⟶ X)), (∀ v, r v ≫ s = 𝟙 _) →
    nativeDiscPointSections F (fun v => r v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (r v)) →
    nativeDiscPointStalkJets s F r

open private eval_scalar from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointevaluation

variable {X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
  {z : V → X} {ε : ∀ y, X.presheaf.stalk (z y) →+* ℂ}

local notation "IC" => 𝓘(ℂ, F)

private lemma germ_jet (hs : nativeDiscPointSections F z ε) (v : V) :
    ∃ d : X.presheaf.stalk (z v) → F →L[ℂ] ℂ,
      ∀ (W : X.Opens) (hv : z v ∈ W) (a : Γ(X, W)) (g : V → ℂ),
        (∀ᶠ y in 𝓝 v, ∀ hy : z y ∈ W, g y = ε y (X.presheaf.germ W (z y) hy a)) →
          d (X.presheaf.germ W (z v) hv a) = mfderiv IC 𝓘(ℂ) g v := by
  choose U hu b he using fun a : X.presheaf.stalk (z v) => X.presheaf.exists_germ_eq a
  choose e _ h using fun a => hs.1.2 (U a) v (hu a)
  refine ⟨fun a => mfderiv IC 𝓘(ℂ) (fun y => e a y (b a)) v, ?_⟩
  intro W hv a g hg
  let k := X.presheaf.germ W (z v) hv a
  obtain ⟨O, ho, i, j, hh⟩ := X.presheaf.germ_eq (z v) (hu k) hv (b k) a (he k)
  have eq : (fun y => e k y (b k)) =ᶠ[𝓝 v] g := by
    filter_upwards [hs.1.1.continuousAt.eventually (O.isOpen.eventually_mem ho), hg] with y hy hy'
    have ha := congrArg (X.presheaf.germ O (z y) hy) hh
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at ha
    exact (h k y (i.le hy) _).trans ((congrArg (ε y) ha).trans (hy' (j.le hy)).symm)
  exact eq.mfderiv_eq

omit [TopologicalSpace V] in
private lemma common_section (v : V) (a b : X.presheaf.stalk (z v)) :
    ∃ (W : X.Opens) (hw : z v ∈ W) (f g : Γ(X, W)),
      X.presheaf.germ W (z v) hw f = a ∧ X.presheaf.germ W (z v) hw g = b := by
  obtain ⟨U, hu, f, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨L, hl, g, rfl⟩ := X.presheaf.exists_germ_eq b
  let i : U ⊓ L ⟶ U := homOfLE inf_le_left
  let j : U ⊓ L ⟶ L := homOfLE inf_le_right
  exact ⟨U ⊓ L, ⟨hu, hl⟩, X.presheaf.map i.op f, X.presheaf.map j.op g,
    X.presheaf.germ_res_apply _ _ _ _, X.presheaf.germ_res_apply _ _ _ _⟩

private lemma ring_rules (hs : nativeDiscPointSections F z ε) (v : V)
    (d : X.presheaf.stalk (z v) → F →L[ℂ] ℂ)
    (hd : ∀ (W : X.Opens) (hv : z v ∈ W) (a : Γ(X, W)) (g : V → ℂ),
      (∀ᶠ y in 𝓝 v, ∀ hy : z y ∈ W, g y = ε y (X.presheaf.germ W (z y) hy a)) →
        d (X.presheaf.germ W (z v) hv a) = mfderiv IC 𝓘(ℂ) g v)
    (a b : X.presheaf.stalk (z v)) :
    d (a + b) = d a + d b ∧ d (a * b) = ε v a • d b + ε v b • d a := by
  obtain ⟨W, hw, f, g, rfl, rfl⟩ := common_section v a b
  obtain ⟨e, -, he⟩ := hs.1.2 W v hw
  let h := fun (k : Γ(X, W)) (y : V) => e y k
  have hd' (k : Γ(X, W)) : d (X.presheaf.germ W (z v) hw k) = mvfderiv IC (h k) v :=
    hd W hw k (h k) (Eventually.of_forall fun y hy => he y hy _)
  have hm (k : Γ(X, W)) : MDifferentiableAt IC 𝓘(ℂ) (h k) v :=
    (hs.2 W v hw k (h k) (Eventually.of_forall fun y hy => he y hy _)).mdifferentiableAt
      (by simp)
  have ha : h (f + g) = h f + h g := funext fun y => map_add (e y) _ _
  have hb : h (f * g) = h f * h g := funext fun y => map_mul (e y) _ _
  rw [← map_add, ← map_mul, hd', hd', hd', hd', ha, hb, mvfderiv_add (hm f) (hm g),
    mvfderiv_mul (hm f) (hm g), ← he v hw f, ← he v hw g]
  exact ⟨rfl, rfl⟩

private lemma component_jet {n : ℕ} (v : V) (ψ : V → Fin n → ℂ)
    (hψ : ContMDiffAt IC 𝓘(ℂ, Fin n → ℂ) ∞ ψ v) (i : Fin n) (e : F) :
    (mfderiv IC 𝓘(ℂ) (fun y => ψ y i) v : F →L[ℂ] ℂ) e =
      (mfderiv IC 𝓘(ℂ, Fin n → ℂ) ψ v : F →L[ℂ] (Fin n → ℂ)) e i := by
  let p : (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have he := mfderiv_comp v (p.mdifferentiableAt) (hψ.mdifferentiableAt (by simp))
  rw [ContinuousLinearMap.mfderiv_eq] at he
  exact DFunLike.congr_fun he e

/-- Differentiate the local sections on the given carrier and evaluate the same
map on each tuple of directions. -/
theorem native_disc_marking_pointstalkjets : nativeDiscMarkingPointstalkjetsContract := by
  intro X s F _ _ V _ _ _ r hr hs
  unfold nativeDiscPointStalkJets
  intro z ε v R c
  obtain ⟨d, hd⟩ := germ_jet hs v
  have h := ring_rules hs v d hd
  refine ⟨d, fun a b => (h a b).1, fun a b => (h a b).2, ?_, hd, ?_⟩
  · intro w
    have he := hd ⊤ trivial (nativeDiscPointScalars s w) (fun _ => w)
      (Eventually.of_forall fun y _ => (eval_scalar s (r y) (hr y) w).symm)
    exact he.trans mfderiv_const
  intro n W hv a ψ hψ A E
  have he (i) : ∀ᶠ y in 𝓝 v, ∀ hy : z y ∈ W, ψ y i =
      ε y (X.presheaf.germ W (z y) hy (a i)) := hψ.mono fun _ hy _ => hy.choose_spec i
  have hm : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, Fin n → ℂ) ∞ ψ v :=
    contMDiffAt_pi_space.mpr fun i => hs.2 W v hv (a i) (fun y => ψ y i) (he i)
  let P := (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, Fin n → ℂ) ψ v : F →L[ℂ] (Fin n → ℂ))
  refine (Pi.basisFun_det_apply (fun j => P (E j))).trans ?_
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  rw [Matrix.of_apply, hd W hv (a i) (fun y => ψ y i) (he i)]
  exact (component_jet v ψ hm i (E j)).symm

end DifferentialGeometry.PDE.RicciFlow
end
