/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointimplicit
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # Local equations from the full affine Jacobian -/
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

/-- The ratios identify the local point image with part of an algebraic set.
Use the full Jacobian rank of generators of its vanishing ideal. -/
def nativeDiscPointMinors {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) (d : ℕ) : Prop :=
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (Away.isLocalizationElem (hv b) (hv a)) y
  ∀ y : Y, ∃ (S : Set Y) (b : Fin (n + 1)) (V : Set (Fin (n + 1) → ℂ)) (l : ℕ)
      (P : Fin l → MvPolynomial (Fin (n + 1)) ℂ),
    IsOpen S ∧ y ∈ S ∧ (∀ x ∈ S, j (m x) ∈ Proj.basicOpen (gradeℂ n) (v b)) ∧
    Topology.IsEmbedding (fun x : S => Z b x.val) ∧
    (∀ᶠ w in 𝓝 (Z b y), w ∈ Z b '' S ↔ w ∈ V) ∧
    V = MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ V) ∧
    Ideal.span (Set.range P) = MvPolynomial.vanishingIdeal ℂ V ∧
    let A := fun z => Matrix.of fun i a => MvPolynomial.eval z (MvPolynomial.pderiv a (P i))
    d + (A (Z b y)).rank = n + 1 ∧ ∀ z ∈ V, (A z).rank ≤ (A (Z b y)).rank

/-- A maximal independent subsystem of equations cuts out the same local set. -/
def nativeDiscMarkingPointminorsContract : Prop :=
  ∀ {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n))
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)) (d : ℕ),
    nativeDiscPointMinors n j q d → nativeDiscPointImplicit n j q d

open private polynomial_smooth affine_minors from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal
open private minor_onto from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceBorder

private lemma pick_rows {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (hk : A.rank = k) :
    ∃ s : Fin k → Fin m, LinearIndependent ℂ (A.row ∘ s) := by
  classical
  obtain ⟨ι, a, ha, he, hi⟩ := exists_linearIndependent' ℂ A.row
  let : Fintype ι := Fintype.ofInjective a ha
  have hc : Fintype.card ι = k := by
    rw [← hk, A.rank_eq_finrank_span_row, ← he]
    exact linearIndependent_iff_card_eq_finrank_span.mp hi
  let e := Fintype.equivFinOfCardEq hc
  exact ⟨a ∘ e.symm, hi.comp e.symm e.symm.injective⟩

private lemma pick_minor {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (hk : A.rank = k) :
    ∃ (s : Fin k → Fin m) (t : Fin k → Fin n), (A.submatrix s t).det ≠ 0 := by
  obtain ⟨s, hs⟩ := pick_rows A hk
  let B := A.submatrix s id
  have hB : LinearIndependent ℂ B.row := hs
  obtain ⟨t, ht⟩ := pick_rows B.transpose (by
    rw [Matrix.rank_transpose, hB.rank_matrix, Fintype.card_fin])
  refine ⟨s, t, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  exact ht

open MvPolynomial

private lemma eval_minor {m n k : ℕ} (P : Fin m → MvPolynomial (Fin n) ℂ)
    (s : Fin k → Fin m) (t : Fin k → Fin n) (z : Fin n → ℂ) :
    let A := Matrix.of fun i a => eval z (pderiv a (P i))
    let J := Matrix.of fun i a => pderiv a (P i)
    (A.submatrix s t).det = eval z (J.submatrix s t).det := by
  intro A J
  rw [RingHom.map_det]
  rfl

private lemma regular_minor_germ {m n k : ℕ} (V : Set (Fin n → ℂ))
    (P : Fin m → MvPolynomial (Fin n) ℂ) (a : Fin n → ℂ) (ha : a ∈ V)
    (he : V = zeroLocus ℂ (vanishingIdeal ℂ V))
    (hspan : Ideal.span (Set.range P) = vanishingIdeal ℂ V)
    (s : Fin k → Fin m) (t : Fin k → Fin n)
    (hdet : eval a ((Matrix.of fun i l => pderiv l (P i)).submatrix s t).det ≠ 0)
    (hr : ∀ z ∈ V, (Matrix.of fun i l => eval z (pderiv l (P i))).rank ≤ k) :
    ∃ F : (Fin n → ℂ) → Fin k → ℂ, ContDiffAt ℂ 2 F a ∧
      Function.Surjective (fderiv ℂ F a) ∧ ∀ᶠ w in 𝓝 a, w ∈ V ↔ F w = 0 := by
  let J := Matrix.of fun i l => pderiv l (P i)
  have hv (z) (hz : z ∈ V) (i l) :
      eval z (J.submatrix (Fin.cons i s) (Fin.cons l t)).det = 0 := by
    rw [← eval_minor P (Fin.cons i s) (Fin.cons l t) z]
    by_contra h
    have hle := ((Matrix.of fun i l => eval z (pderiv l (P i))).rank_submatrix_le
      (Fin.cons i s) (Fin.cons l t)).trans (hr z hz)
    rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hle
    exact Nat.not_succ_le_self k hle
  let F := fun z i => eval z (P (s i))
  have hzero (j) : eval a (P j) = 0 := by
    have h : P j ∈ vanishingIdeal ℂ V := by
      rw [← hspan]
      exact Ideal.subset_span (Set.mem_range_self j)
    exact mem_vanishingIdeal_iff.mp h a ha
  let Q := fun z j => eval z (P j)
  have hq : ContDiff ℂ 2 Q := contDiff_pi.mpr fun j => polynomial_smooth (P j)
  have hf : ContDiffAt ℂ 2 F a := contDiffAt_pi.mpr fun j =>
    (polynomial_smooth (P (s j))).contDiffAt
  have hsur : Function.Surjective (fderiv ℂ F a) := by
    intro b
    obtain ⟨w, hw⟩ := minor_onto (fderiv ℂ Q a) s t ((affine_minors P a s t).trans_ne hdet) b
    refine ⟨w, ?_⟩
    funext j
    exact (DFunLike.congr_fun (fderiv_apply (hf.differentiableAt (by decide)) j) w).symm.trans
      ((DFunLike.congr_fun (fderiv_apply (hq.differentiable (by decide) a) (s j)) w).trans
        (congrFun hw j))
  obtain ⟨G, L, hG, hL, hg, hl, hsol, hret⟩ :=
    native_disc_marking_kernel F a (funext fun j => hzero (s j)) hf hsur
  have hres := native_disc_marking_residual V P s t he hspan hv G (hG.symm ▸ ha)
    (by rw [hG]; exact hdet) hg (hsol.mono fun _ h j => congrFun h.1 j)
  refine ⟨F, hf, hsur, ?_⟩
  have ht := (hl.continuous.continuousAt (x := a)).tendsto
  rw [hL] at ht
  filter_upwards [hret, ht.eventually hres] with w hw hmem
  refine ⟨fun h => ?_, fun h => hw h ▸ hmem.1⟩
  funext j
  have hj : P (s j) ∈ vanishingIdeal ℂ V := by
    rw [← hspan]
    exact Ideal.subset_span (Set.mem_range_self _)
  exact mem_vanishingIdeal_iff.mp hj w h

/-- A nonvanishing minor of maximal rank gives independent equations.
The bordered minors force the residual equations on the whole local graph. -/
theorem native_disc_marking_pointminors : nativeDiscMarkingPointminorsContract := by
  intro M n j Y _ q d h
  unfold nativeDiscPointImplicit
  intro m ε v hv Z y
  obtain ⟨S, b, V, l, P, ho, hy, hb, hj, he, hV, hspan, hd, hr⟩ := h y
  let A := fun z => Matrix.of fun i a => eval z (pderiv a (P i))
  let a := Z b y
  have ha : a ∈ V := he.self_of_nhds.mp ⟨y, hy, rfl⟩
  obtain ⟨s, t, hs⟩ := pick_minor (A a) rfl
  obtain ⟨F, hf, hsur, hloc⟩ :=
    regular_minor_germ V P a ha hV hspan s t ((eval_minor P s t a).symm.trans_ne hs) hr
  refine ⟨S, b, (A a).rank, F, ho, hy, hb, hj, hd, hf, hsur, ?_⟩
  filter_upwards [he, hloc] with w hw hw'
  exact hw.trans hw'

end DifferentialGeometry.PDE.RicciFlow
end
