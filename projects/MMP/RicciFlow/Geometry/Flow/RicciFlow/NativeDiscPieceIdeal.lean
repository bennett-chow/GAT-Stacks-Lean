/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceBorder

/-! # Affine Jacobians and the vanishing ideal -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- A nonzero minor of generators of the full vanishing ideal.
Its borders vanish on the original affine locus, even outside
the chosen principal open. -/
def nativeDiscPieceIdeal {n : ℕ} (X : Set (Fin n → ℂ)) (a : Fin n → ℂ) : Prop :=
  ∃ (k m : ℕ) (P : Fin m → MvPolynomial (Fin n) ℂ) (s : Fin k → Fin m) (t : Fin k → Fin n),
    let I := MvPolynomial.vanishingIdeal ℂ X
    let J := Matrix.of fun i l => MvPolynomial.pderiv l (P i)
    X = MvPolynomial.zeroLocus ℂ I ∧ Ideal.span (Set.range P) = I ∧
    MvPolynomial.eval a (J.submatrix s t).det ≠ 0 ∧
    ∀ y ∈ X, ∀ i l, MvPolynomial.eval y
      (J.submatrix (Fin.cons i s) (Fin.cons l t)).det = 0

/-- Turn vanishing on the affine set into simultaneous polynomial
coefficients for the actual complex Jacobian. -/
def nativeDiscPieceIdealContract : Prop :=
  ∀ {n : ℕ} (X : Set (Fin n → ℂ)) (a : Fin n → ℂ),
    nativeDiscPieceIdeal X a → nativeDiscPieceBorder X a

section Polynomial

open MvPolynomial

variable {m n : ℕ}

private lemma polynomial_smooth (P : MvPolynomial (Fin n) ℂ) :
    ContDiff ℂ 2 (fun y => eval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).contDiff

private lemma polynomial_derivative (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) (l : Fin n) :
    fderiv ℂ (fun z => eval z P) y (Pi.single l 1) = eval y (pderiv l P) := by
  have hd (p : MvPolynomial (Fin n) ℂ) :=
    (polynomial_smooth p).differentiable (by decide) y
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, _root_.map_zero]
    rw [(hasFDerivAt_const (𝕜 := ℂ) a y).fderiv]
    rfl
  | add p q hp hq =>
    simp only [map_add]
    rw [fderiv_fun_add (hd p) (hd q), _root_.add_apply, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, eval_X, pderiv_mul, map_add]
    let L := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j
    change fderiv ℂ (fun z => eval z p * L z) y (Pi.single l 1) = _
    rw [fderiv_fun_mul (hd p) (L.differentiableAt (x := y)), L.hasFDerivAt.fderiv,
      _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, hp, pderiv_X]
    by_cases h : j = l
    · subst j
      simp [L, mul_comm, add_comm]
    simp [L, h, mul_comm]

private lemma affine_minors (P : Fin m → MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ)
    {k : ℕ} (s : Fin k → Fin m) (t : Fin k → Fin n) :
    let Q := fun z i => eval z (P i)
    let J := Matrix.of fun i l => pderiv l (P i)
    let A := Matrix.of fun i l => fderiv ℂ Q y (Pi.single l 1) i
    (A.submatrix s t).det = eval y (J.submatrix s t).det := by
  intro Q J A
  have hq : ContDiff ℂ 2 Q := contDiff_pi.mpr fun i => polynomial_smooth (P i)
  rw [RingHom.map_det]
  refine congrArg Matrix.det ?_
  ext i j
  change fderiv ℂ Q y (Pi.single (t j) 1) (s i) = eval y (pderiv (t j) (P (s i)))
  exact (DFunLike.congr_fun (fderiv_apply (hq.differentiable (by decide) y) (s i))
    (Pi.single (t j) 1)).symm.trans (polynomial_derivative (P (s i)) y (t j))

end Polynomial

open MvPolynomial in
/-- Membership in the full vanishing ideal supplies one coefficient
list per border. Evaluate only after fixing these polynomials. -/
theorem native_disc_piece_ideal : nativeDiscPieceIdealContract := by
  intro n X a h
  obtain ⟨k, m, P, s, t, hx, hs, hd, hv⟩ := h
  let J := Matrix.of fun i l => pderiv l (P i)
  let B := fun i l => (J.submatrix (Fin.cons i s) (Fin.cons l t)).det
  have hb (i : Fin m) (l : Fin n) : B i l ∈ Ideal.span (Set.range P) := by
    rw [hs]
    exact mem_vanishingIdeal_iff.mpr fun y hy => hv y hy i l
  choose R hR using fun i l =>
    (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin n) ℂ)).mp (hb i l)
  let Q := fun y i => eval y (P i)
  let W := fun y i l b => eval y (R i l b)
  have hq : ContDiff ℂ 2 Q := contDiff_pi.mpr fun i => polynomial_smooth (P i)
  have hw : Continuous W := continuous_pi fun i => continuous_pi fun l =>
    continuous_pi fun b => (polynomial_smooth (R i l b)).continuous
  refine ⟨k, m, Q, s, t, W, hq.contDiffAt, ?_, hw.continuousAt, ?_⟩
  · exact (affine_minors P a s t).trans_ne hd
  refine Eventually.of_forall fun y => ⟨?_, ?_⟩
  · rw [hx, ← hs, zeroLocus_span]
    constructor
    · intro h'
      exact funext fun i => h' _ (Set.mem_range_self i)
    intro hy
    rintro p ⟨i, rfl⟩
    exact congrFun hy i
  intro i l
  refine (affine_minors P y (Fin.cons i s) (Fin.cons l t)).trans ?_
  change eval y (B i l) = ∑ b, eval y (R i l b) * eval y (P b)
  rw [← hR i l]
  simp only [_root_.map_sum, smul_eq_mul, map_mul]

end DifferentialGeometry.PDE.RicciFlow
end
