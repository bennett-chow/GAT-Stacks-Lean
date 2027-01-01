/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpatchring
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Ordinary openness of the regular locus and its chart images -/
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

/-- The regular points have the ordinary open topology with the same patch germs. -/
def nativeDiscPointRegularOpen {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) : Prop :=
  let R := {y | IsRegularLocalRing (M.presheaf.stalk (q y (IsLocalRing.closedPoint ℂ)))}
  IsOpen R ∧ nativeDiscPointPatchRing n j (fun y : R => q y.val)

/-- Detect regularity on the full point space by the actual projective coordinate rings. -/
def nativeDiscMarkingPointregopenContract : Prop :=
  ∀ {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] [JacobsonSpace M]
    (n : ℕ) (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j]
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) (d : ℕ),
    (∀ y, q y ≫ j ≫ baseℂ n = 𝟙 _) →
    (∀ x : M, IsClosed {x} → ringKrullDim (M.presheaf.stalk x) = d) →
    nativeDiscPointPatchRing n j q → nativeDiscPointRegularOpen n j q

open MvPolynomial
open private polynomial_smooth from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal
open private pick_minor eval_minor from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointminors
open private point_of_zero prime_by_eval germ_present ratios_onto from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpatchring
open private evaluate_constant from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointconstants

private lemma rank_near {l n : ℕ} (P : Fin l → MvPolynomial (Fin n) ℂ) (z : Fin n → ℂ) :
    let A := fun w => Matrix.of fun i a => eval w (pderiv a (P i))
    ∀ᶠ w in 𝓝 z, (A z).rank ≤ (A w).rank := by
  intro A
  obtain ⟨s, t, hs⟩ := pick_minor (A z) rfl
  let J := Matrix.of fun i a => pderiv a (P i)
  have hn : eval z (J.submatrix s t).det ≠ 0 := (eval_minor P s t z).symm.trans_ne hs
  filter_upwards [(polynomial_smooth (J.submatrix s t).det).continuous.continuousAt.eventually_ne
    hn] with w hw
  have h := (A w).rank_submatrix_le s t
  have hd : ((A w).submatrix s t).det ≠ 0 := (eval_minor P s t w).trans_ne hw
  rwa [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at h

variable {M : Scheme.{0}} [IsIntegral M] [IsLocallyNoetherian M] [JacobsonSpace M]

private lemma closed_rank {n l : ℕ} {U : M.Opens} (hu : IsAffineOpen U)
    (ρ : MvPolynomial (Fin n) ℂ →+* Γ(M, U)) (hρ : Function.Surjective ρ)
    (P : Fin l → MvPolynomial (Fin n) ℂ) (hP : Ideal.span (Set.range P) = RingHom.ker ρ)
    (t : U) (w : Fin n → ℂ)
    (ht : (hu.primeIdealOf t).asIdeal.comap ρ = RingHom.ker (eval w)) :
    IsClosed {t.val} ∧ (IsLocalRing.maximalIdeal (M.presheaf.stalk t.val)).spanFinrank +
      (Matrix.of fun i a => eval w (pderiv a (P i))).rank = n := by
  obtain ⟨hk, hm, hf⟩ := germ_present hu ρ hρ w t ht
  refine ⟨?_, native_disc_marking_pointjets.{0}.1 P w _ (hk.trans hP.symm) hm hf⟩
  obtain ⟨x, hx, he⟩ := point_of_zero hu ρ hρ w (fun p hp => by
    change eval w p = 0
    rw [← RingHom.mem_ker, ← ht, Ideal.mem_comap, RingHom.mem_ker.mp hp]
    exact Ideal.zero_mem _)
  have hxt : x = t := by
    apply hu.isoSpec.hom.homeomorph.injective
    apply PrimeSpectrum.ext
    apply Ideal.comap_injective_of_surjective ρ hρ
    exact he.trans ht.symm
  exact hxt ▸ hx

private lemma regular_patch {n : ℕ} {U : M.Opens} (hu : IsAffineOpen U)
    (ρ : MvPolynomial (Fin n) ℂ →+* Γ(M, U)) (hρ : Function.Surjective ρ)
    (d : ℕ) (hd : ∀ x : M, IsClosed {x} → ringKrullDim (M.presheaf.stalk x) = d)
    (t : U) (w : Fin n → ℂ) (ht : (hu.primeIdealOf t).asIdeal.comap ρ = RingHom.ker (eval w))
    (hr : IsRegularLocalRing (M.presheaf.stalk t.val)) :
    ∀ᶠ (z : Fin n → ℂ) in 𝓝 w, ∀ x : U, (hu.primeIdealOf x).asIdeal.comap ρ = RingHom.ker (eval z) →
      IsRegularLocalRing (M.presheaf.stalk x.val) := by
  obtain ⟨l, P, hP⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (RingHom.ker ρ))
  obtain ⟨hc, he⟩ := closed_rank hu ρ hρ P hP t w ht
  have heq : (IsLocalRing.maximalIdeal (M.presheaf.stalk t.val)).spanFinrank = d := by
    have h := ((isRegularLocalRing_iff _).mp hr).trans (hd _ hc)
    exact_mod_cast h
  filter_upwards [rank_near P w] with z hz
  intro x hx
  obtain ⟨hc', he'⟩ := closed_rank hu ρ hρ P hP x z hx
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hd _ hc']
  have : (IsLocalRing.maximalIdeal (M.presheaf.stalk x.val)).spanFinrank ≤ d := by omega
  exact_mod_cast this

omit [IsIntegral M] [IsLocallyNoetherian M] [JacobsonSpace M] in
private lemma patch_coordinates (n : ℕ) (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j]
    {Y : Type*} (q : Y → (Sℂ ⟶ M)) (hs : ∀ y, q y ≫ j ≫ baseℂ n = 𝟙 _)
    (b : Fin (n + 1)) :
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y
  let W := Proj.basicOpen (gradeℂ n) (v b)
  let U := j ⁻¹ᵁ W
  let φ := (j.app W).hom.comp (Proj.awayToSection (gradeℂ n) (v b)).hom
  let a := (algebraMap (gradeℂ n 0) (Away (gradeℂ n) (v b))).comp (nativeDiscPointConstants n)
  let ρ := φ.comp (eval₂Hom a (fun i => Away.isLocalizationElem (hv b) (hv i)))
  Function.Surjective ρ ∧ ∀ y : Y, ∀ hy : j (m y) ∈ W,
    (ε y).comp ((M.presheaf.germ U (m y) hy).hom.comp ρ) = eval (Z b y) := by
  intro m ε v hv Z W U φ a ρ
  have hW := Proj.isAffineOpen_basicOpen (gradeℂ n) (v b) (hv b) Nat.one_pos
  constructor
  · let e := Proj.basicOpenIsoAway (gradeℂ n) (v b) (hv b) Nat.one_pos
    have hφ : Function.Surjective φ :=
      (j.app_surjective W hW).comp e.commRingCatIsoToRingEquiv.surjective
    have hg := native_disc_marking_pointgrading n
    exact hφ.comp (ratios_onto (nativeDiscPointConstants n) hg.2.2.1.surjective _
      (native_disc_proj_span (gradeℂ n) v hv hg.2.1 b))
  · intro y hy
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, ρ, eval₂Hom_C, eval_C]
      have hh := evaluate_constant (gradeℂ n) j (nativeDiscPointConstants n) (v b) (hv b)
        q y (hs y) hy r
      rw [nativeDiscPatchEval, dite_eq_left hy] at hh
      exact hh
    intro i
    simp only [RingHom.comp_apply, ρ, eval₂Hom_X', eval_X]
    unfold Z
    rw [nativeDiscPatchEval, dite_eq_left hy]
    rfl

/-- A maximal minor at the regular point stays nonzero in ambient complex coordinates.
Every point of the old image near it therefore comes from the regular subspace. -/
theorem native_disc_marking_pointregopen : nativeDiscMarkingPointregopenContract := by
  intro M _ _ _ n j _ Y _ q d hs hd h
  unfold nativeDiscPointRegularOpen
  intro R
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y
  have near (b : Fin (n + 1)) (y : Y) (hy : y ∈ R)
      (hb : j (m y) ∈ Proj.basicOpen (gradeℂ n) (v b)) :
      ∀ᶠ w in 𝓝 (Z b y), ∀ x, j (m x) ∈ Proj.basicOpen (gradeℂ n) (v b) →
        Z b x = w → x ∈ R := by
    let W := Proj.basicOpen (gradeℂ n) (v b)
    let U := j ⁻¹ᵁ W
    let φ := (j.app W).hom.comp (Proj.awayToSection (gradeℂ n) (v b)).hom
    let a := (algebraMap (gradeℂ n 0) (Away (gradeℂ n) (v b))).comp (nativeDiscPointConstants n)
    let ρ := φ.comp (eval₂Hom a (fun i => Away.isLocalizationElem (hv b) (hv i)))
    have hu : IsAffineOpen U :=
      (Proj.isAffineOpen_basicOpen (gradeℂ n) (v b) (hv b) Nat.one_pos).preimage j
    have pc := patch_coordinates n j q hs b
    have hp (x : Y) (hx : j (m x) ∈ W) :
        (hu.primeIdealOf ⟨m x, hx⟩).asIdeal.comap ρ = RingHom.ker (eval (Z b x)) := by
      have : IsLocalHom (ε x) := Scheme.isLocalHom_stalkClosedPointTo' (q x)
      exact prime_by_eval hu ⟨m x, hx⟩ ρ (ε x) (Z b x) (pc.2 x hx)
    filter_upwards [regular_patch hu ρ pc.1 d hd ⟨m y, hb⟩ (Z b y) (hp y hb) hy] with w hw
    intro x hx hxe
    exact hw ⟨m x, hx⟩ (hxe ▸ hp x hx)
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨S, b, ho, hS, hb, hj, _⟩ := h y
    let t : S := ⟨y, hS⟩
    have hc : Tendsto (fun x : S => Z b x.val) (𝓝 t) (𝓝 (Z b y)) :=
      hj.continuous.continuousAt
    change R ∈ 𝓝 t.val
    rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq, Filter.mem_map]
    exact (hc.eventually (near b y hy (hb y hS))).mono fun x hx =>
      hx x.val (hb _ x.property) rfl
  unfold nativeDiscPointPatchRing
  intro _ _ _ _ _ y
  obtain ⟨S, b, ho, hS, hb, hj, he⟩ := h y.val
  let S' := (Subtype.val : R → Y) ⁻¹' S
  refine ⟨S', b, ho.preimage continuous_subtype_val, hS, fun x hx => hb _ hx, ?_, ?_⟩
  · have hmap : Set.MapsTo (Subtype.val : R → Y) S' S := fun _ hx => hx
    exact hj.comp (Topology.IsEmbedding.subtypeVal.restrict hmap)
  filter_upwards [he, near b y.val y.property (hb _ hS)] with w hw hr
  refine Iff.trans ?_ hw
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.val, hx, rfl⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨⟨x, hr x (hb _ hx) rfl⟩, hx, rfl⟩

end DifferentialGeometry.PDE.RicciFlow
end
