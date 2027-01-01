/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcharttrace
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Constant evaluation and projective ratios over the complex base -/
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

/-- Test just the standard affine ratios on the chosen complex patch. -/
def nativeDiscPointRatioChart {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (u : F → (Sℂ ⟶ M)) (x : F) (b : Fin (n + 1)) : Prop :=
  let m := fun y => u y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (u y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  (∀ᶠ y in 𝓝 x, j (m y) ∈ Proj.basicOpen (gradeℂ n) (v b)) ∧
  ContDiffAt ℂ ∞ (fun y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y) x

/-- Evaluate the homogeneous localization of every ground scalar, and recover
the original regular patch predicate using the equation over the complex base. -/
def nativeDiscMarkingPointconstantsContract : Prop :=
  ∀ {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n)) (s : M ⟶ Sℂ),
    j ≫ baseℂ n = s →
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
      (u : F → (Sℂ ⟶ M)), (∀ y, u y ≫ s = 𝟙 _) →
    ∀ (x : F) (b : Fin (n + 1)),
      let m := fun y => u y (IsLocalRing.closedPoint ℂ)
      let ε := fun y => nativeDiscPointEvaluation (u y)
      let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
      let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
      (j (m x) ∈ Proj.basicOpen (gradeℂ n) (v b) → ∀ a : ℂ,
        nativeDiscPatchEval (gradeℂ n) j m ε (v b)
          (algebraMap (gradeℂ n 0) (Away (gradeℂ n) (v b)) (nativeDiscPointConstants n a)) x =
          a) ∧
      (nativeDiscPointRatioChart n j u x b ↔
        nativeDiscRegularPatch (gradeℂ n) j v hv m ε x b)

private lemma base_section {P : Scheme.{0}} (U : P.Opens) (s : P ⟶ Sℂ)
    {R A : CommRingCat.{0}} (C : CommRingCat.of ℂ ⟶ R) (l : R ⟶ A)
    (φ : A ⟶ Γ(P, U)) (g : U.toScheme ⟶ Spec A)
    (hbase : U.ι ≫ s = g ≫ Spec.map l ≫ Spec.map C)
    (ht : g.appTop = (Scheme.ΓSpecIso A).hom ≫ φ ≫ U.topIso.inv) (a : ℂ) :
    P.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (nativeDiscPointScalars s a) =
      φ (l (C a)) := by
  have hu : U.ι.appTop ≫ U.topIso.hom =
      P.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
    erw [← P.presheaf.map_comp]
    rfl
  have he : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ s.appTop ≫
      U.ι.appTop ≫ U.topIso.hom = C ≫ l ≫ φ := by
    rw [← Category.assoc s.appTop, ← Scheme.Hom.comp_appTop, hbase]
    simp only [Scheme.Hom.comp_appTop, ht, Category.assoc,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [← hu]
  exact ConcreteCategory.congr_hom he a

private lemma scalar_on_patch {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒢 : ℕ → σ) [GradedRing 𝒢]
    (c : ℂ →+* ↥(𝒢 0)) (f : A) (hf : f ∈ 𝒢 1) (a : ℂ) :
    let s := Proj.toSpecZero 𝒢 ≫ Spec.map (CommRingCat.ofHom c)
    let U := Proj.basicOpen 𝒢 f
    (Proj 𝒢).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op
      (nativeDiscPointScalars s a) =
      Proj.awayToSection 𝒢 f (algebraMap (𝒢 0) (Away 𝒢 f) (c a)) := by
  intro s U
  let l := CommRingCat.ofHom (algebraMap (𝒢 0) (Away 𝒢 f))
  let C := CommRingCat.ofHom c
  have hbase : U.ι ≫ s = Proj.basicOpenToSpec 𝒢 f ≫ Spec.map l ≫ Spec.map C := by
    apply (cancel_epi (Proj.basicOpenIsoSpec 𝒢 f hf one_pos).inv).mp
    rw [← Category.assoc]
    change Proj.awayι 𝒢 f hf one_pos ≫ Proj.toSpecZero 𝒢 ≫ Spec.map C =
      (Proj.basicOpenIsoSpec 𝒢 f hf one_pos).inv ≫
        (Proj.basicOpenIsoSpec 𝒢 f hf one_pos).hom ≫ Spec.map l ≫ Spec.map C
    rw [Proj.awayι_toSpecZero_assoc, Iso.inv_hom_id_assoc]
  exact base_section U s C l (Proj.awayToSection 𝒢 f) (Proj.basicOpenToSpec 𝒢 f)
    hbase (Proj.basicOpenToSpec_app_top 𝒢 f) a

private lemma evaluate_constant {M : Scheme.{0}} {σ : Type*} {A : Type}
    [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒢 : ℕ → σ) [GradedRing 𝒢]
    (j : M ⟶ Proj 𝒢) (c : ℂ →+* ↥(𝒢 0)) (f : A) (hf : f ∈ 𝒢 1)
    {F : Type*} (u : F → (Sℂ ⟶ M)) (x : F)
    (hu : u x ≫ j ≫ Proj.toSpecZero 𝒢 ≫ Spec.map (CommRingCat.ofHom c) = 𝟙 _)
    (hx : j (u x (IsLocalRing.closedPoint ℂ)) ∈ Proj.basicOpen 𝒢 f) (a : ℂ) :
    nativeDiscPatchEval 𝒢 j (fun y => u y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (u y)) f
      (algebraMap (𝒢 0) (Away 𝒢 f) (c a)) x = a := by
  let s := Proj.toSpecZero 𝒢 ≫ Spec.map (CommRingCat.ofHom c)
  have he := (native_disc_marking_pointevaluation j s (u x) hu).2.1 a
  unfold nativeDiscPatchEval
  rw [dite_eq_left hx, ← scalar_on_patch 𝒢 c f hf a]
  rw [← j.germ_stalkMap_apply, (Proj 𝒢).presheaf.germ_res_apply, j.germ_stalkMap_apply]
  exact he

/-- The degree-zero map is evaluation through the given base. Every element
in degree zero is a constant polynomial, including on the regular subspace. -/
theorem native_disc_marking_pointconstants :
    nativeDiscMarkingPointconstantsContract := by
  intro M n j s hj F _ _ u hu x b m ε v hv
  have h (y : F) (hy : j (m y) ∈ Proj.basicOpen (gradeℂ n) (v b)) (a : ℂ) :=
    evaluate_constant (gradeℂ n) j (nativeDiscPointConstants n) (v b) (hv b) u y
      (by rw [hj, hu]) hy a
  refine ⟨h x, ?_, ?_⟩
  · rintro ⟨hh, hd⟩
    refine ⟨hh, ?_, contDiffAt_pi.mp hd⟩
    intro r
    obtain ⟨a, rfl⟩ := (native_disc_marking_pointgrading n).2.2.1.2 r
    filter_upwards [hh] with y hy
    exact (h y hy a).trans (h x hh.self_of_nhds a).symm
  · rintro ⟨hh, -, hd⟩
    exact ⟨hh, contDiffAt_pi.mpr hd⟩

end DifferentialGeometry.PDE.RicciFlow
end
