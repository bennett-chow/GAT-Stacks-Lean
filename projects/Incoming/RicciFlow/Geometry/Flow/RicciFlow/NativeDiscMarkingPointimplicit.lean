/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgraphatlas
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Regular zeros in the original projective patches -/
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

/-- A neighborhood embedded by the ordinary ratios, locally cut out by regular equations.
Include the normalized pivot itself as a coordinate in the ambient vector space. -/
def nativeDiscPointImplicit {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) (d : ℕ) : Prop :=
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y
  ∀ y : Y, ∃ (S : Set Y) (b : Fin (n + 1)) (k : ℕ) (P : (Fin (n + 1) → ℂ) → Fin k → ℂ),
    IsOpen S ∧ y ∈ S ∧ (∀ x ∈ S, j (m x) ∈ Proj.basicOpen (gradeℂ n) (v b)) ∧
    Topology.IsEmbedding (fun x : S => Z b x.val) ∧
    d + k = n + 1 ∧ ContDiffAt ℂ 2 P (Z b y) ∧ Function.Surjective (fderiv ℂ P (Z b y)) ∧
    ∀ᶠ w in 𝓝 (Z b y), w ∈ Z b '' S ↔ P w = 0

/-- Use the kernel of the actual derivative for the linear chart projection. -/
def nativeDiscMarkingPointimplicitContract : Prop :=
  ∀ {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M))
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F],
    nativeDiscPointImplicit n j q (Module.finrank ℂ F) → nativeDiscPointGraphAtlas n j q F

open private piece_upgrade piece_open from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingChartpiece

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

private lemma implicit_projection {n k : ℕ} (D : Type*) [NormedAddCommGroup D]
    [NormedSpace ℂ D] [FiniteDimensional ℂ D] (F : (Fin n → ℂ) → Fin k → ℂ) (x : Fin n → ℂ)
    (hnk : Module.finrank ℂ D + k = n) (hx : F x = 0) (hf : ContDiffAt ℂ 2 F x)
    (hs : Function.Surjective (fderiv ℂ F x)) :
    ∃ (L₀ : (Fin n → ℂ) →L[ℂ] D) (G : D → Fin n → ℂ),
      G (L₀ x) = x ∧ ContDiffAt ℂ 2 G (L₀ x) ∧
      (∀ᶠ z in 𝓝 (L₀ x), F (G z) = 0 ∧ L₀ (G z) = z) ∧
      ∀ᶠ y in 𝓝 x, F y = 0 → G (L₀ y) = y := by
  let A := fderiv ℂ F x
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  have hA (v) : A (L v) = v := hL v
  let P := fun y => y - L (A y)
  let H := fun y => P y + L (F y)
  have hP : ContDiff ℂ 2 P :=
    contDiff_id.sub (L.contDiff.comp A.contDiff)
  have hH : ContDiffAt ℂ 2 H x := hP.contDiffAt.add (L.contDiff.contDiffAt.comp x hf)
  have hD : HasFDerivAt H
      ((ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) x := by
    have h₀ := (hasFDerivAt_id (𝕜 := ℂ) x).sub
      (L.hasFDerivAt.comp x A.hasFDerivAt)
    have h₁ := h₀.add (L.hasFDerivAt.comp x (hf.differentiableAt (by decide)).hasFDerivAt)
    simp only [A, sub_add_cancel] at h₁
    exact h₁
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let e := hH.toOpenPartialHomeomorph H hD hn
  have he : (e : (Fin n → ℂ) → Fin n → ℂ) = H := rfl
  have hpx : P x = H x := by simp [H, hx]
  have hi : ContDiffAt ℂ 2 e.symm (P x) := by
    rw [hpx]
    exact hH.to_localInverse hD hn
  have he₀ : x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hD hn
  have he₁ : P x ∈ e.target := hpx ▸ e.map_source he₀
  have ha (y) : A (H y) = F y := by simp [H, P, map_add, map_sub, hA]
  have hb (y) : A (P y) = 0 := by simp [P, map_sub, hA]
  have hk : Module.finrank ℂ A.ker = n - k := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at h
    change Module.finrank ℂ A.toLinearMap.ker = n - k
    omega
  let Z : D ≃L[ℂ] A.ker := ContinuousLinearEquiv.ofFinrankEq (by rw [hk]; omega)
  let B : (Fin n → ℂ) →L[ℂ] A.ker :=
    (ContinuousLinearMap.id ℂ _ - L.comp A).codRestrict A.ker hb
  let R := A.ker.subtypeL.comp Z.toContinuousLinearMap
  let U := Z.symm.toContinuousLinearMap.comp B
  have hrec (y) : R (U y) = P y := by
    change (Z (Z.symm (B y))).val = P y
    rw [Z.apply_symm_apply]
    rfl
  refine ⟨U, e.symm ∘ R, ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, hrec, hpx, ← he, e.left_inv he₀]
  · exact (show ContDiffAt ℂ 2 e.symm (R (U x)) by rw [hrec]; exact hi).comp _
      R.contDiff.contDiffAt
  · filter_upwards [R.continuous.continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds (show R (U x) ∈ e.target by rw [hrec]; exact he₁))] with z hz
    have heq : H (e.symm (R z)) = R z := e.right_inv hz
    have hF : F (e.symm (R z)) = 0 := by
      rw [← ha, heq]
      exact (Z z).property
    refine ⟨hF, ?_⟩
    have hB : B (e.symm (R z)) = Z z := by
      apply Subtype.ext
      change P (e.symm (R z)) = R z
      simpa only [H, hF, _root_.map_zero, add_zero] using heq
    change Z.symm (B (e.symm (R z))) = z
    rw [hB, Z.symm_apply_apply]
  filter_upwards [e.open_source.mem_nhds he₀] with y hy hfy
  rw [Function.comp_apply, hrec, show P y = H y by simp [H, hfy], ← he, e.left_inv hy]

private lemma implicit_chart {Y : Type*} [TopologicalSpace Y] {n k : ℕ} (J : Y → Fin n → ℂ)
    (hj : Topology.IsEmbedding J) (a : Y) (F : (Fin n → ℂ) → Fin k → ℂ)
    (hnk : Module.finrank ℂ D + k = n) (hf : ContDiffAt ℂ 2 F (J a))
    (hs : Function.Surjective (fderiv ℂ F (J a)))
    (he : ∀ᶠ w in 𝓝 (J a), w ∈ Set.range J ↔ F w = 0) :
    ∃ (c : OpenPartialHomeomorph Y D) (L : (Fin n → ℂ) →L[ℂ] D),
      a ∈ c.source ∧ (∀ x ∈ c.source, c x = L (J x)) ∧
      ContDiffOn ℂ ∞ (J ∘ c.symm) c.target := by
  obtain ⟨L, G, hG, hg, h₁, h₂⟩ := implicit_projection D F (J a) hnk
    (he.self_of_nhds.mp (Set.mem_range_self a)) hf hs
  let : Nonempty Y := ⟨a⟩
  let g := Function.invFun J ∘ G
  have hγ : J ∘ g =ᶠ[𝓝 (L (J a))] G := by
    filter_upwards [h₁, hg.continuousAt.eventually (hG.symm ▸ he :
      ∀ᶠ w in 𝓝 (G (L (J a))), w ∈ Set.range J ↔ F w = 0)] with z hz hz'
    exact Function.invFun_eq (hz'.mpr hz.1)
  have hs' : ∀ᶠ x in 𝓝 a, g (L (J x)) = x ∧
      ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, D) ∞ L (J x) := by
    filter_upwards [hj.continuous.continuousAt.eventually (he.and h₂)] with x hx
    refine ⟨?_, L.contDiff.contDiffAt.contMDiffAt⟩
    rw [show g (L (J x)) = Function.invFun J (G (L (J x))) from rfl,
      hx.2 (hx.1.mp (Set.mem_range_self x)), Function.leftInverse_invFun hj.injective x]
  have ht : ∀ᶠ z in 𝓝 (L (J a)), L (J (g z)) = z ∧
      ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, Fin n → ℂ) ∞ (J ∘ g) z := by
    filter_upwards [h₁, hγ.eventuallyEq_nhds, piece_upgrade hg] with z hz he' hg'
    exact ⟨(congrArg L he'.eq_of_nhds).trans hz.2, hg'.contMDiffAt.congr_of_eventuallyEq he'⟩
  obtain ⟨c, hc, hL, hd⟩ := piece_open J hj a L g hs' ht
  exact ⟨c, L, hc, fun x hx => (hL x hx).1, fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp (hd z hz)).contDiffWithinAt⟩

/-- Straighten at the given point, then extend the chart from its open neighborhood.
The local defining equations need not cut out any other part of the projective image. -/
theorem native_disc_marking_pointimplicit : nativeDiscMarkingPointimplicitContract := by
  intro M n j Y _ q F _ _ _ h
  unfold nativeDiscPointGraphAtlas
  intro m ε v hv Z y
  obtain ⟨S, b, k, P, ho, hy, hb, hj, hd, hf, hs, he⟩ := h y
  let J := fun x : S => Z b x.val
  have hr : Set.range J = Z b '' S := by
    ext w
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩, fun ⟨x, hx, heq⟩ => ⟨⟨x, hx⟩, heq⟩⟩
  have ht : ∀ᶠ w in 𝓝 (Z b y), w ∈ Set.range J ↔ P w = 0 := by rw [hr]; exact he
  obtain ⟨c, L, hc, hL, hg⟩ := implicit_chart J hj ⟨y, hy⟩ P hd hf hs ht
  let e := ho.isOpenEmbedding_subtypeVal
  refine ⟨c.lift_openEmbedding e, b, L, ⟨⟨y, hy⟩, hc, rfl⟩, ?_, hg⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hb x.val x.property, (c.lift_openEmbedding_apply e).trans (hL x hx)⟩

end DifferentialGeometry.PDE.RicciFlow
end
