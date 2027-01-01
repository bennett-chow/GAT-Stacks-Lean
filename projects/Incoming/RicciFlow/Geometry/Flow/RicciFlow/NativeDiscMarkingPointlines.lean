/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointzeros
import DifferentialGeometry.Topology.ProjectiveSpace.Topology
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Ordinary ratio charts from projective lines -/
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

/-- The degree-one fragment of the external homogeneous point tests, on the
original carriers with the pinned quotient topology. -/
def nativeDiscPointLines {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) : Prop :=
  ∃ e : Y → Projectivization ℂ (Fin (n + 1) → ℂ), Topology.IsEmbedding e ∧
    ∀ (y : Y) (g : MvPolynomial (Fin (n + 1)) ℂ), g.IsHomogeneous 1 →
      (g ∈ (j (q y (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (e y).rep g = 0)

/-- Extract the actual standard ratio chart topology using just linear forms. -/
def nativeDiscMarkingPointlinesContract : Prop :=
  ∀ {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)),
    (∀ y, q y ≫ j ≫ baseℂ n = 𝟙 _) →
    nativeDiscPointLines n j q → nativeDiscPointRatioEmbedding n j q

open MvPolynomial
open private evaluate_constant from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointconstants

variable {n : ℕ}
local notation "Vec" => (Fin (n + 1) → ℂ)
local notation "Lin" => Projectivization ℂ Vec

private lemma normalize_cont (b : Fin (n + 1)) :
    let U := {p : Lin | p.rep b ≠ 0}
    IsOpen U ∧ ContinuousOn (fun p : Lin => (p.rep b)⁻¹ • p.rep) U := by
  intro U
  let f := (Projectivization.mk' ℂ : {x : Vec // x ≠ 0} → Lin)
  have hq : Topology.IsQuotientMap f := DifferentialGeometry.ProjectiveSpace.isQuotientMap_mk' ℂ _
  have hb : f ⁻¹' U = {x | x.val b ≠ 0} := by
    ext x
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x.val x.property
    change (Projectivization.mk ℂ x.val x.property).rep b ≠ 0 ↔ x.val b ≠ 0
    rw [← hc, Units.smul_def, Pi.smul_apply, smul_eq_mul]
    simp [c.ne_zero]
  have hf : Continuous (fun x : {x : Vec // x ≠ 0} => x.val b) :=
    (continuous_apply b).comp continuous_subtype_val
  have ho : IsOpen U := by
    rw [← hq.isOpen_preimage, hb]
    exact isOpen_ne_fun hf continuous_const
  refine ⟨ho, (hq.continuousOn_isOpen_iff ho).mpr ?_⟩
  rw [hb]
  have hn : ContinuousOn (fun x : {x : Vec // x ≠ 0} => (x.val b)⁻¹ • x.val)
      {x | x.val b ≠ 0} :=
    (hf.continuousOn.inv₀ fun _ hx => hx).smul continuous_subtype_val.continuousOn
  apply hn.congr
  intro x _
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x.val x.property
  change ((Projectivization.mk ℂ x.val x.property).rep b)⁻¹ •
    (Projectivization.mk ℂ x.val x.property).rep = _
  rw [← hc, Units.smul_def, Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ c.ne_zero, mul_one]

private lemma normalized_embedding {Y : Type*} [TopologicalSpace Y] (e : Y → Lin)
    (he : Topology.IsEmbedding e) (b : Fin (n + 1)) (hb : ∀ x, (e x).rep b ≠ 0) :
    Topology.IsEmbedding (fun x => ((e x).rep b)⁻¹ • (e x).rep) := by
  let g := fun x => ((e x).rep b)⁻¹ • (e x).rep
  have hg : Continuous g :=
    (normalize_cont b).2.comp_continuous he.continuous hb
  have hz (x : Y) : g x ≠ 0 :=
    smul_ne_zero (inv_ne_zero (hb x)) (e x).rep_nonzero
  let h := fun x => (⟨g x, hz x⟩ : {v : Vec // v ≠ 0})
  let f := (Projectivization.mk' ℂ : {x : Vec // x ≠ 0} → Lin)
  have hfe : f ∘ h = e := by
    funext x
    change Projectivization.mk ℂ (g x) (hz x) = e x
    exact ((Projectivization.mk_eq_mk_iff' ℂ _ _ _ (e x).rep_nonzero).mpr
      ⟨((e x).rep b)⁻¹, rfl⟩).trans (e x).mk_rep
  have hh : Topology.IsEmbedding h := by
    apply Topology.IsEmbedding.of_comp (hg.subtype_mk hz)
      (DifferentialGeometry.ProjectiveSpace.continuous_mk' ℂ Vec)
    exact hfe.symm ▸ he
  exact Topology.IsEmbedding.subtypeVal.comp hh

private lemma linear_fraction (a b : Fin (n + 1)) (c : ℂ)
    (hp : X a - C c * X b ∈ gradeℂ n 1) :
    let hf := isHomogeneous_X ℂ b
    Away.isLocalizationElem (𝒜 := gradeℂ n) hf hp =
      Away.isLocalizationElem (𝒜 := gradeℂ n) hf (isHomogeneous_X ℂ a) -
      algebraMap (gradeℂ n 0) (Away (gradeℂ n) (X b)) (nativeDiscPointConstants n c) := by
  intro hf
  apply val_injective
  rw [val_sub]
  let B := (⟨(X b : MvPolynomial _ ℂ) ^ 1, 1, rfl⟩ : Submonoid.powers (X b))
  change Localization.mk ((X a - C c * X b) ^ 1) B =
    Localization.mk (X a ^ 1) B - Localization.mk (C c) 1
  rw [Localization.sub_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  use 1
  simp only [B, pow_one, mul_one, OneMemClass.coe_one, one_mul]
  ring

private lemma ratio_at_line {M : Scheme.{0}} (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} (q : Y → (Sℂ ⟶ M)) (y : Y) (hs : q y ≫ j ≫ baseℂ n = 𝟙 _)
    (w : Vec) (hw : ∀ g : MvPolynomial (Fin (n + 1)) ℂ, g.IsHomogeneous 1 →
      (g ∈ (j (q y (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔ eval w g = 0))
    (b : Fin (n + 1)) :
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  let hv := isHomogeneous_X ℂ (σ := Fin (n + 1))
  (j (m y) ∈ Proj.basicOpen (gradeℂ n) (X b) ↔ w b ≠ 0) ∧
    (j (m y) ∈ Proj.basicOpen (gradeℂ n) (X b) → ∀ a,
      nativeDiscPatchEval (gradeℂ n) j m ε (X b)
        (Away.isLocalizationElem (𝒜 := gradeℂ n) (hv b) (hv a)) y = (w b)⁻¹ * w a) := by
  intro m ε hv
  have hb : j (m y) ∈ Proj.basicOpen (gradeℂ n) (X b) ↔ w b ≠ 0 := by
    rw [Proj.mem_basicOpen]
    exact not_congr ((hw _ (hv b)).trans (by rw [eval_X]))
  refine ⟨hb, ?_⟩
  intro hy a
  let c := (w b)⁻¹ * w a
  let p := X a - C c * X b
  have hp : p.IsHomogeneous 1 := (hv a).sub ((hv b).C_mul c)
  have hpw : eval w p = 0 := by
    rw [show p = X a - C c * X b from rfl, map_sub, map_mul, eval_X, eval_C, eval_X]
    unfold c
    rw [mul_right_comm, inv_mul_cancel₀ (hb.mp hy), one_mul, sub_self]
  have he : j (m y) ∉ Proj.basicOpen (gradeℂ n) p := by
    rw [Proj.mem_basicOpen]
    exact not_not.mpr ((hw p hp).mpr hpw)
  have : IsLocalHom (ε y) := Scheme.isLocalHom_stalkClosedPointTo' (q y)
  have hz := not_ne_iff.mp
    (mt (native_disc_row_value (gradeℂ n) j (m y) (ε y) (hv b) hy hp Nat.one_pos).1.mp he)
  have hc := evaluate_constant (gradeℂ n) j (nativeDiscPointConstants n) (X b) (hv b) q y hs hy c
  rw [nativeDiscPatchEval, dite_eq_left hy] at hc ⊢
  unfold nativeDiscProjValue at hz
  rw [linear_fraction a b c hp, map_sub, map_sub, map_sub, map_sub, sub_eq_zero] at hz
  exact hz.trans hc

/-- Linear homogeneous tests on the same projective image recover normalized
coordinates and hence the topology of the actual scheme ratio maps. -/
theorem native_disc_marking_pointlines : nativeDiscMarkingPointlinesContract := by
  intro M n j Y _ q hs h
  obtain ⟨e, he, hl⟩ := h
  unfold nativeDiscPointRatioEmbedding
  intro m ε v hv Z b S
  have h' (y : Y) := ratio_at_line j q y (hs y) (e y).rep (hl y) b
  constructor
  · have hS : S = e ⁻¹' {p : Projectivization ℂ (Fin (n + 1) → ℂ) | p.rep b ≠ 0} :=
      Set.ext fun y => (h' y).1
    rw [hS]
    exact (normalize_cont b).1.preimage he.continuous
  have hz : (fun x : S => Z b x.val) =
      (fun x : S => ((e x.val).rep b)⁻¹ • (e x.val).rep) := by
    funext x a
    exact (h' x.val).2 x.property a
  rw [hz]
  exact normalized_embedding (fun x : S => e x.val) (he.comp .subtypeVal) b
    (fun x => (h' x.val).1.mp x.property)

end DifferentialGeometry.PDE.RicciFlow
end
