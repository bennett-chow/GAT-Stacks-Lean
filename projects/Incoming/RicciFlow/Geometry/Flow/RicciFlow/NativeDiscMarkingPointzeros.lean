/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointregopen
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Affine equations on full complex point charts -/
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

/-- Only the ordinary topology of the standard ratio charts, with no image premise. -/
def nativeDiscPointRatioEmbedding {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) : Prop :=
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y
  ∀ b, let S := {x | j (m x) ∈ Proj.basicOpen (gradeℂ n) (v b)}
       IsOpen S ∧ Topology.IsEmbedding (fun x : S => Z b x.val)

/-- Recover the entire affine zero set on every patch, then the local image germs. -/
def nativeDiscMarkingPointzerosContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    [IsClosedImmersion j] (s : M ⟶ Sℂ), j ≫ baseℂ n = s →
    let Y := ptsℂ s
    let q := fun y : Y => y.val
    let m := fun y => q y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (q y)
    let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
    let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
    let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
      (Away.isLocalizationElem (hv b) (hv a)) y
    (∀ b,
      let W := Proj.basicOpen (gradeℂ n) (v b)
      let φ := (j.app W).hom.comp (Proj.awayToSection (gradeℂ n) (v b)).hom
      let a := (algebraMap (gradeℂ n 0) (Away (gradeℂ n) (v b))).comp (nativeDiscPointConstants n)
      let ρ := φ.comp (MvPolynomial.eval₂Hom a (fun i => Away.isLocalizationElem (hv b) (hv i)))
      Set.BijOn (Z b) {x | j (m x) ∈ W} (MvPolynomial.zeroLocus ℂ (RingHom.ker ρ))) ∧
    ∀ [TopologicalSpace Y], nativeDiscPointRatioEmbedding n j q → nativeDiscPointPatchRing n j q

open MvPolynomial
open private prime_by_eval point_of_zero from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpatchring
open private patch_coordinates from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointregopen

private lemma eval_ker_eq {n : ℕ} (z w : Fin n → ℂ)
    (h : RingHom.ker (eval z) = RingHom.ker (eval w)) : z = w := by
  funext i
  have hz : X i - C (w i) ∈ RingHom.ker (eval z) := by
    rw [h, RingHom.mem_ker, map_sub, eval_X, eval_C, sub_self]
  rwa [RingHom.mem_ker, map_sub, eval_X, eval_C, sub_eq_zero] at hz

private lemma full_patch {M : Scheme.{0}} (s : M ⟶ Sℂ) [LocallyOfFiniteType s]
    {n : ℕ} {U : M.Opens} (hu : IsAffineOpen U)
    (ρ : MvPolynomial (Fin n) ℂ →+* Γ(M, U)) (hρ : Function.Surjective ρ)
    (Z : ptsℂ s → Fin n → ℂ)
    (he : ∀ y, ∀ h : y.val (IsLocalRing.closedPoint ℂ) ∈ U,
      (nativeDiscPointEvaluation y.val).comp
        ((M.presheaf.germ U (y.val (IsLocalRing.closedPoint ℂ)) h).hom.comp ρ) = eval (Z y)) :
    Set.BijOn Z {y | y.val (IsLocalRing.closedPoint ℂ) ∈ U} (zeroLocus ℂ (RingHom.ker ρ)) := by
  have := LocallyOfFiniteType.jacobsonSpace s
  let m := fun y : ptsℂ s => y.val (IsLocalRing.closedPoint ℂ)
  have hp (y : ptsℂ s) (hy : m y ∈ U) :
      (hu.primeIdealOf ⟨m y, hy⟩).asIdeal.comap ρ = RingHom.ker (eval (Z y)) := by
    have : IsLocalHom (nativeDiscPointEvaluation y.val) := Scheme.isLocalHom_stalkClosedPointTo' _
    exact prime_by_eval hu ⟨m y, hy⟩ ρ _ (Z y) (he y hy)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy p h
    change eval (Z y) p = 0
    rw [← RingHom.mem_ker, ← hp y hy, Ideal.mem_comap, RingHom.mem_ker.mp h]
    exact Ideal.zero_mem _
  · intro y hy z hz h
    have hx : (⟨m y, hy⟩ : U) = ⟨m z, hz⟩ := by
      apply hu.isoSpec.hom.homeomorph.injective
      apply PrimeSpectrum.ext
      apply Ideal.comap_injective_of_surjective ρ hρ
      exact (hp y hy).trans (h.symm ▸ (hp z hz).symm)
    have he : m y = m z := congrArg (Subtype.val : U → M) hx
    exact (pointEquivClosedPoint s).injective (Subtype.ext he)
  intro w hw
  obtain ⟨t, hc, ht⟩ := point_of_zero hu ρ hρ w hw
  obtain ⟨y, hy⟩ := (pointEquivClosedPoint s).surjective ⟨t.val, hc⟩
  have hyt : m y = t.val := congrArg Subtype.val hy
  have hm : m y ∈ U := hyt.symm ▸ t.property
  refine ⟨y, hm, eval_ker_eq _ _ ?_⟩
  have ht' : (⟨m y, hm⟩ : U) = t := Subtype.ext hyt
  exact (hp y hm).symm.trans (ht'.symm ▸ ht)

/-- Over the prescribed base every closed point is an actual complex point.
The same germ computation works in every patch, including empty patches. -/
theorem native_disc_marking_pointzeros : nativeDiscMarkingPointzerosContract := by
  intro M _ n j _ s hj Y q m ε v hv Z
  have := (native_disc_marking_pointgrading n).2.2.2.2.1
  have : IsProper s := by rw [← hj]; infer_instance
  have hs (y : Y) : q y ≫ j ≫ baseℂ n = 𝟙 _ := by rw [hj]; exact y.property
  have allCharts (b : Fin (n + 1)) :=
    full_patch s ((Proj.isAffineOpen_basicOpen (gradeℂ n) (v b) (hv b) Nat.one_pos).preimage j)
      _ (patch_coordinates n j q hs b).1 (Z b) (patch_coordinates n j q hs b).2
  refine ⟨allCharts, ?_⟩
  intro _ h
  unfold nativeDiscPointPatchRing
  intro _ _ _ _ _ y
  have hg := (native_disc_marking_pointgrading n).2.1
  obtain ⟨b, hb⟩ := (native_disc_proj_cover (gradeℂ n) v hv hg).1 (j (m y))
  refine ⟨_, b, (h b).1, hb, fun _ hx => hx, (h b).2, Eventually.of_forall fun w => ?_⟩
  exact Set.ext_iff.mp (allCharts b).image_eq w

end DifferentialGeometry.PDE.RicciFlow
end
