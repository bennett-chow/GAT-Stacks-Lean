/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceRows

/-! # Kernel identities from bordered minors -/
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

/-- Select a nonzero minor of the actual complex differential.
Each bordering determinant belongs to the ideal of the equations
with coefficients continuous at the chosen point. -/
def nativeDiscPieceBorder {n : ℕ} (X : Set (Fin n → ℂ)) (a : Fin n → ℂ) : Prop :=
  ∃ (k m : ℕ) (Q : (Fin n → ℂ) → Fin m → ℂ) (s : Fin k → Fin m) (t : Fin k → Fin n)
    (R : (Fin n → ℂ) → Fin m → Fin n → Fin m → ℂ),
    let J := fun y => Matrix.of fun i l => fderiv ℂ Q y (Pi.single l 1) i
    ContDiffAt ℂ 2 Q a ∧ ((J a).submatrix s t).det ≠ 0 ∧ ContinuousAt R a ∧
    ∀ᶠ y in 𝓝 a, (y ∈ X ↔ Q y = 0) ∧
      ∀ i l, ((J y).submatrix (Fin.cons i s) (Fin.cons l t)).det =
        ∑ b, R y i l b * Q y b

/-- Recover surjectivity and the kernel identities including the
empty selected subsystem. -/
def nativeDiscPieceBorderContract : Prop :=
  ∀ {n : ℕ} (X : Set (Fin n → ℂ)) (a : Fin n → ℂ),
    nativeDiscPieceBorder X a → nativeDiscPieceRows X a

section Border

variable {m n k : ℕ}

private lemma border_expansion (J : Matrix (Fin m) (Fin n) ℂ)
    (s : Fin k → Fin m) (t : Fin k → Fin n) (i : Fin m) (l : Fin n) :
    (J.submatrix (Fin.cons i s) (Fin.cons l t)).det =
      ∑ b : Fin (k + 1), (-1 : ℂ) ^ (b : ℕ) *
        J ((Fin.cons i s : Fin (k + 1) → Fin m) b) l *
        (J.submatrix ((Fin.cons i s : Fin (k + 1) → Fin m) ∘ b.succAbove) t).det := by
  rw [Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.submatrix_apply, Fin.cons_zero, Matrix.submatrix_submatrix]
  simp only [Function.comp_def, Fin.cons_succ]

private lemma border_direction (J : Matrix (Fin m) (Fin n) ℂ)
    (s : Fin k → Fin m) (t : Fin k → Fin n) (i : Fin m) (v : Fin n → ℂ)
    (h : ∀ a, ∑ l, v l * J (s a) l = 0) :
    (J.submatrix s t).det * (∑ l, v l * J i l) =
      ∑ l, v l * (J.submatrix (Fin.cons i s) (Fin.cons l t)).det := by
  let row : Fin (k + 1) → Fin m := Fin.cons i s
  let c := fun b : Fin (k + 1) =>
    (-1 : ℂ) ^ (b : ℕ) * (J.submatrix (row ∘ b.succAbove) t).det
  have he (l : Fin n) : (J.submatrix row (Fin.cons l t)).det =
      ∑ b, c b * J (row b) l := by
    rw [show row = Fin.cons i s from rfl, border_expansion]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold c row
    ring
  change _ = ∑ l, v l * (J.submatrix row (Fin.cons l t)).det
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun l b => v l * (c b * J (row b) l))]
  have hb (b) : (∑ l, v l * (c b * J (row b) l)) = c b * ∑ l, v l * J (row b) l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp_rw [hb]
  rw [Fin.sum_univ_succ]
  have hc : c 0 = (J.submatrix s t).det := by
    simp [c, row, Function.comp_def]
  simp only [hc, row, Fin.cons_zero, Fin.cons_succ, h, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]

private lemma direction_sum (L : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ))
    (v : Fin n → ℂ) (i : Fin m) :
    L v i = ∑ l, v l * L (Pi.single l 1) i := by
  have h : (∑ l, v l • (Pi.single l 1 : Fin n → ℂ)) = v := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    L v i = L (∑ l, v l • (Pi.single l 1 : Fin n → ℂ)) i := by rw [h]
    _ = _ := by simp [_root_.map_sum, Finset.sum_apply]

private lemma minor_onto (L : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ))
    (s : Fin k → Fin m) (t : Fin k → Fin n)
    (h : ((Matrix.of fun i l => L (Pi.single l 1) i).submatrix s t).det ≠ 0) :
    Function.Surjective (fun v a => L v (s a)) := by
  let M := (Matrix.of fun i l => L (Pi.single l 1) i).submatrix s t
  have hs : Function.Surjective M.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
  intro b
  obtain ⟨w, hw⟩ := hs b
  refine ⟨∑ j, w j • (Pi.single (t j) 1 : Fin n → ℂ), ?_⟩
  funext a
  rw [← hw]
  simp only [_root_.map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, M, Matrix.submatrix_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Border

/-- The new column carries the direction. Only the cofactor of
the new row contributes on the selected kernel. -/
theorem native_disc_piece_border : nativeDiscPieceBorderContract := by
  intro n X a h
  obtain ⟨k, m, Q, s, t, R, hq, hn, hr, he⟩ := h
  let J := fun y => Matrix.of fun i l => fderiv ℂ Q y (Pi.single l 1) i
  let D := fun y => ((J y).submatrix s t).det
  let F := fun y j => Q y (s j)
  have hf : ContDiffAt ℂ 2 F a := contDiffAt_pi.mpr fun i =>
    (contDiffAt_pi.mp hq) (s i)
  have hd (y) (hy : DifferentiableAt ℂ Q y) (v) (j) :
      fderiv ℂ F y v j = fderiv ℂ Q y v (s j) := by
    have hf' : DifferentiableAt ℂ F y :=
      differentiableAt_pi.mpr fun i => (differentiableAt_pi.mp hy) (s i)
    exact (DFunLike.congr_fun (fderiv_apply hf' j) v).symm.trans
      (DFunLike.congr_fun (fderiv_apply hy (s j)) v)
  have ho : Function.Surjective (fderiv ℂ F a) := by
    intro b
    obtain ⟨v, hv⟩ := minor_onto (fderiv ℂ Q a) s t hn b
    exact ⟨v, funext fun j => (hd a (hq.differentiableAt (by decide)) v j).trans
      (congrFun hv j)⟩
  have hc : ContinuousAt D a := by
    let U := fun L : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) =>
      Matrix.of fun i j => L (Pi.single (t j) 1) (s i)
    have hu : Continuous U := by
      apply continuous_matrix
      intro i j
      change Continuous (fun L : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) =>
        L (Pi.single (t j) 1) (s i))
      fun_prop
    exact hu.matrix_det.continuousAt.comp
      (hq.fderiv_right (m := 1) (by decide)).continuousAt
  refine ⟨k, m, F, Q, D, R, hf, hq, ho, hc, hn, hr, ?_⟩
  filter_upwards [he, hq.eventually (by decide)] with y hy hqy
  refine ⟨hy.1.trans ⟨fun h' => ⟨by simp [F, h']; rfl, h'⟩, And.right⟩, ?_⟩
  intro v hv i
  have hzero (j) : ∑ l, v l * J y (s j) l = 0 := by
    refine (direction_sum (fderiv ℂ Q y) v (s j)).symm.trans ?_
    rw [← hd y (hqy.differentiableAt (by decide)), hv]
    rfl
  rw [direction_sum (fderiv ℂ Q y) v i]
  refine (border_direction (J y) s t i v hzero).trans ?_
  exact Finset.sum_congr rfl fun l _ => congrArg (v l * ·) (hy.2 i l)

end DifferentialGeometry.PDE.RicciFlow
end
