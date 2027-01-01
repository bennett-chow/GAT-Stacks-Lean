/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.LocalMixedMassBound
import DifferentialGeometry.Tensor.Alternating.Determinant
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
Distinct-factor positivity and local C0 mixed-mass bounds in every positive
complex dimension, on the original fixed Euclidean model.
-/
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.MixedMass
namespace DifferentialGeometry.ComplexDifferential.MixedLocalMass

/-- The original standard complex-model fundamental form. -/
def omega (d : ℕ) : RealForm d 2 :=
  (1 / 2 : ℝ) • ddC (fun x : Model d => ‖x‖ ^ 2) 0

/-- Semipositivity is an actual alternating-form diagonal inequality. -/
def SemipositiveForm {d : ℕ} (α : RealForm d 2) : Prop :=
  α.compContinuousLinearMap (complexJ d) = α ∧
    ∀ w : Model d, 0 ≤ α ![w,complexJ d w]

/-- A complex covector produces its native rank-one fundamental form. -/
def rankOneForm {d : ℕ} (ℓ : Model d →L[ℂ] ℂ) : RealForm d 2 :=
  (1 / 2 : ℝ) • ddC (fun x : Model d => ‖ℓ x‖ ^ 2) 0

/-- Actual smooth-psh diagonals, with no supplied mixed positivity. -/
def IsPSHOn {d : ℕ} (u : Model d → ℝ) (Ω : Set (Model d)) : Prop :=
  ∀ x ∈ Ω, ∀ w : Model d, 0 ≤ ddC u x ![w,complexJ d w]

/-- Fixed equally spaced radii; j=0 and j=n+1 are the prescribed endpoints. -/
def radius (n : ℕ) (r R : ℝ) (j : ℕ) : ℝ :=
  r + (R - r) * (j : ℝ) / (n + 1 : ℝ)

/-- Replacing the first j potential factors by the fixed reference form. -/
def stageForm {n : ℕ} (u : Fin (n + 1) → Model (n + 1) → ℝ)
    (j : ℕ) (i : Fin (n + 1)) (x : Model (n + 1)) : RealForm (n + 1) 2 :=
  if i.val < j then omega (n + 1) else ddC (u i) x

/-- Literal unnormalized top coefficient of the stage's distinct factors. -/
def stageDensity {n : ℕ} (u : Fin (n + 1) → Model (n + 1) → ℝ)
    (j : ℕ) (x : Model (n + 1)) : ℝ := mixedMass (stageForm u j) x

/-- Actual mixed weight with the active potential omitted, in inherited order. -/
def stageWeight {n : ℕ} (u : Fin (n + 1) → Model (n + 1) → ℝ)
    (i : Fin (n + 1)) (x : Model (n + 1)) : RealForm (n + 1) (2 * n) :=
  mixedWedge n (fun k => stageForm u i.val (i.succAbove k) x)

/-- Fixed-model algebra only: no metric-dependent J-adapted frame is constructed. -/
def RankOneContract : Prop :=
  (∀ (n : ℕ) (α : RealForm (n + 1) 2), SemipositiveForm α →
    ∃ ℓ : Fin (n + 1) → Model (n + 1) →L[ℂ] ℂ,
      α = ∑ i, rankOneForm (ℓ i)) ∧
  (∀ (n : ℕ) (ℓ : Fin (n + 1) → Model (n + 1) →L[ℂ] ℂ),
    topCoeff (n := n) rfl (mixedWedge (n + 1) (fun i => rankOneForm (ℓ i))) =
      Complex.normSq (Matrix.det (fun i j => ℓ i (basisVector (n + 1) j))))

/-- Distinct semipositive factors produce a dual-positive native mixed weight. -/
def MixedConeContract : Prop :=
  ∀ n : ℕ,
    SemipositiveForm (omega (n + 1)) ∧
    (∀ w : Model (n + 1), (omega (n + 1)) ![w,complexJ (n + 1) w] = ‖w‖ ^ 2) ∧
    topCoeff (n := n) rfl (mixedWedge (n + 1) (fun _ => omega (n + 1))) =
      ((n + 1).factorial : ℝ) ∧
    (∀ α : Fin (n + 1) → RealForm (n + 1) 2,
      (∀ i, SemipositiveForm (α i)) →
      0 ≤ topCoeff (n := n) rfl (mixedWedge (n + 1) α)) ∧
    (∀ α : Fin n → RealForm (n + 1) 2,
      (∀ i, SemipositiveForm (α i)) →
      PositiveWeight (mixedWedge n α) ∧
      ∀ β : RealForm (n + 1) 2,
        β.compContinuousLinearMap (complexJ (n + 1)) = β →
        |weightedTrace (mixedWedge n α) β| ≤
          ‖β‖ * weightedTrace (mixedWedge n α) (omega (n + 1)))

/-- Every cutoff, derivative constant and physical volume is geometry-only.
All transfer integrabilities and intermediate estimates are conclusions. -/
def LocalMassContract : Prop :=
  ∀ (n : ℕ) (a : Model (n + 1)) (r R : ℝ), 0 < r → r < R →
    ∃ (χ : Fin (n + 1) → ContDiffBump a) (M : Fin (n + 1) → ℝ),
      (∀ i, (χ i).rIn = radius n r R i.val ∧
        (χ i).rOut = radius n r R (i.val + 1)) ∧
      (∀ i, 0 < M i ∧ ContDiff ℝ ∞ (χ i) ∧ HasCompactSupport (χ i) ∧
        tsupport (χ i) = Metric.closedBall a (radius n r R (i.val + 1)) ∧
        (∀ x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
        (∀ x ∈ Metric.closedBall a (radius n r R i.val), χ i x = 1) ∧
        (∀ x, ‖ddC (χ i) x‖ ≤ M i)) ∧
      (∀ i j : Fin (n + 1), i.val + 1 = j.val →
        ∀ x ∈ tsupport (χ i), χ j x = 1) ∧
      volume (Metric.closedBall a R) < ⊤ ∧
      0 < (volume (Metric.closedBall a R)).toReal ∧
      ∀ (Ω : Set (Model (n + 1))), IsOpen Ω → Metric.closedBall a R ⊆ Ω →
      ∀ (u : Fin (n + 1) → Model (n + 1) → ℝ) (A : Fin (n + 1) → ℝ),
        (∀ i, ContDiffOn ℝ ∞ (u i) Ω) →
        (∀ i, IsPSHOn (u i) Ω) → (∀ i, 0 ≤ A i) →
        (∀ i x, x ∈ Metric.closedBall a R → |u i x| ≤ A i) →
        (∀ j, j ≤ n + 1 → ∀ x ∈ Ω, 0 ≤ stageDensity u j x) ∧
        (∀ x, stageDensity u (n + 1) x = ((n + 1).factorial : ℝ)) ∧
        IntegrableOn (stageDensity u 0) (Metric.ball a r) volume ∧
        (∀ i : Fin (n + 1),
          Integrable (fun x => χ i x * stageDensity u i.val x) volume ∧
          Integrable (fun x => u i x * weightedTrace (stageWeight u i x) (ddC (χ i) x))
            volume ∧
          (∫ x, χ i x * stageDensity u i.val x ∂volume) =
            ∫ x, u i x * weightedTrace (stageWeight u i x) (ddC (χ i) x) ∂volume) ∧
        (∫ x in Metric.ball a r, stageDensity u 0 x ∂volume) ≤
          ∫ x, χ 0 x * stageDensity u 0 x ∂volume ∧
        (∀ i j : Fin (n + 1), i.val + 1 = j.val →
          (∫ x, χ i x * stageDensity u i.val x ∂volume) ≤
            A i * M i * ∫ x, χ j x * stageDensity u j.val x ∂volume) ∧
        (∫ x, χ (Fin.last n) x * stageDensity u n x ∂volume) ≤
          A (Fin.last n) * M (Fin.last n) * ((n + 1).factorial : ℝ) *
            (volume (Metric.closedBall a R)).toReal ∧
        (∫ x in Metric.ball a r, stageDensity u 0 x ∂volume) ≤
          ((n + 1).factorial : ℝ) * (∏ i, A i) * (∏ i, M i) *
            (volume (Metric.closedBall a R)).toReal

/-- Complete arbitrary-dimensional distinct-cone and finite-cutoff mass producer. -/
def FullContract : Prop := RankOneContract ∧ MixedConeContract ∧ LocalMassContract

end DifferentialGeometry.ComplexDifferential.MixedLocalMass

namespace DifferentialGeometry.ComplexDifferential.MixedLocalMass

variable {d : ℕ}

private def formCurry (α : RealForm d 2) : Model d →L[ℝ] Model d →L[ℝ] ℝ :=
  let e := ofSubsingletonLIE (𝕜 := ℝ) (E := Model d) (F := ℝ) (0 : Fin 1)
  e.symm.toLinearIsometry.toContinuousLinearMap.comp (curryFin α)

private theorem formCurry_apply (α : RealForm d 2) (v w : Model d) :
    formCurry α v w = α ![v,w] := by
  change α (Fin.cons v (fun _ : Fin 1 => w)) = α ![v,w]
  congr 1
  ext i; fin_cases i <;> rfl

private theorem form_swap (α : RealForm d 2) (v w : Model d) :
    α ![w,v] = -α ![v,w] := by
  have h := α.toAlternatingMap.map_swap ![v,w] (by decide : (0 : Fin 2) ≠ 1)
  have he : ![v,w] ∘ Equiv.swap 0 1 = ![w,v] := by ext i; fin_cases i <;> simp
  simpa only [he, coe_toAlternatingMap] using h

private theorem form_J {α : RealForm d 2}
    (h : α.compContinuousLinearMap (complexJ d) = α) (v w : Model d) :
    α ![complexJ d v, complexJ d w] = α ![v,w] := by
  have hh := congrArg (fun β : RealForm d 2 => β ![v,w]) h
  change α ((complexJ d) ∘ ![v,w]) = α ![v,w] at hh
  have he : (complexJ d) ∘ ![v,w] = ![complexJ d v, complexJ d w] := by
    ext i; fin_cases i <;> rfl
  rwa [he] at hh

private def formB (α : RealForm d 2) : Model d →L[ℝ] Model d →L[ℝ] ℝ :=
  (formCurry α).bilinearComp (ContinuousLinearMap.id ℝ (Model d)) (complexJ d)

private theorem formB_apply (α : RealForm d 2) (v w : Model d) :
    formB α v w = α ![v,complexJ d w] := by
  simp [formB, formCurry_apply]

private theorem formB_hermitian {α : RealForm d 2}
    (h : α.compContinuousLinearMap (complexJ d) = α) (v w : Model d) :
    formB α (complexJ d v) (complexJ d w) = formB α v w := by
  simpa only [formB_apply] using form_J h v (complexJ d w)

private theorem formB_symm {α : RealForm d 2}
    (h : α.compContinuousLinearMap (complexJ d) = α) (v w : Model d) :
    formB α v w = formB α w v := by
  have hh := form_J h v (complexJ d w)
  rw [complexJ_complexJ, ← formCurry_apply, map_neg, formCurry_apply] at hh
  rw [formB_apply, formB_apply, form_swap α (complexJ d v) w]
  exact hh.symm


/-- The reference form has the native Euclidean normalization. -/
theorem omega_diagonal (w : Model d) : omega d ![w,complexJ d w] = ‖w‖ ^ 2 := by
  rw [omega, ContinuousAlternatingMap.smul_apply, ddC_norm_sq]
  simp only [smul_eq_mul]
  ring

private theorem norm_sq_covector_hessian (ℓ : Model d →L[ℂ] ℂ) (x : Model d) :
    fderiv ℝ (fderiv ℝ (fun y => ‖ℓ y‖ ^ 2)) x =
      2 • (innerSL ℝ (E := ℂ)).bilinearComp (ℓ.restrictScalars ℝ) (ℓ.restrictScalars ℝ) := by
  let L := ℓ.restrictScalars ℝ
  let T := (innerSL ℝ (E := ℂ)).bilinearComp L L
  have hf : fderiv ℝ (fun y => ‖ℓ y‖ ^ 2) = (2 • T : Model d →L[ℝ] Model d →L[ℝ] ℝ) := by
    funext y
    change fderiv ℝ (fun y => ‖L y‖ ^ 2) y = _
    rw [(L.hasFDerivAt.norm_sq).fderiv]
    ext v
    simp [T, L, ContinuousLinearMap.bilinearComp_apply]
  rw [hf]
  exact (2 • T).fderiv

/-- A complex covector gives the literal real-imaginary rank-one area form. -/
theorem rankOneForm_apply (ℓ : Model d →L[ℂ] ℂ) (v w : Model d) :
    rankOneForm ℓ ![v,w] = (ℓ v).re * (ℓ w).im - (ℓ v).im * (ℓ w).re := by
  rw [rankOneForm, ContinuousAlternatingMap.smul_apply, ddC_apply,
    norm_sq_covector_hessian]
  simp [ContinuousLinearMap.bilinearComp_apply, complexJ_apply, Complex.inner,
    Complex.mul_re, Complex.mul_im]
  ring

/-- Covector rank-one forms have the exact squared-norm diagonal. -/
theorem rankOneForm_diagonal (ℓ : Model d →L[ℂ] ℂ) (v : Model d) :
    rankOneForm ℓ ![v,complexJ d v] = ‖ℓ v‖ ^ 2 := by
  rw [rankOneForm_apply]
  simp [complexJ_apply, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]


private theorem complex_smul_decompose (z : ℂ) (v : Model d) :
    z • v = z.re • v + z.im • complexJ d v := by
  rw [complexJ_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, ← add_smul]
  congr 1
  apply Complex.ext <;> simp

private def hermitianPair (α : RealForm d 2) (v w : Model d) : ℂ :=
  ⟨formB α v w, formB α (complexJ d v) w⟩

private theorem hermitianPair_symm {α : RealForm d 2}
    (h : α.compContinuousLinearMap (complexJ d) = α) (v w : Model d) :
    star (hermitianPair α w v) = hermitianPair α v w := by
  apply Complex.ext
  · exact formB_symm h w v
  · change -formB α (complexJ d w) v = formB α (complexJ d v) w
    have hh := formB_hermitian h (complexJ d w) v
    rw [complexJ_complexJ, map_neg] at hh
    rw [← hh]
    simpa only [_root_.neg_apply, neg_neg] using formB_symm h w (complexJ d v)

private theorem hermitianPair_add_left (α : RealForm d 2) (v w z : Model d) :
    hermitianPair α (v + w) z = hermitianPair α v z + hermitianPair α w z := by
  apply Complex.ext <;> simp [hermitianPair, map_add]

private theorem hermitianPair_smul_left (α : RealForm d 2) (c : ℂ) (v w : Model d) :
    hermitianPair α (c • v) w = star c * hermitianPair α v w := by
  rw [complex_smul_decompose]
  apply Complex.ext
  · simp [hermitianPair, map_add, map_smul]
  · simp only [hermitianPair, map_add, map_smul, complexJ_complexJ, map_neg,
      _root_.add_apply, _root_.smul_apply, _root_.neg_apply, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, smul_eq_mul]
    ring

private theorem hermitianPair_add_right (α : RealForm d 2) (v w z : Model d) :
    hermitianPair α v (w + z) = hermitianPair α v w + hermitianPair α v z := by
  apply Complex.ext <;> simp [hermitianPair, map_add]

private theorem hermitianPair_smul_right {α : RealForm d 2}
    (h : α.compContinuousLinearMap (complexJ d) = α) (c : ℂ) (v w : Model d) :
    hermitianPair α v (c • w) = c * hermitianPair α v w := by
  rw [← hermitianPair_symm h v (c • w), hermitianPair_smul_left,
    star_mul, star_star, hermitianPair_symm h v w]
  exact mul_comm _ _

private def hermitianForm (α : RealForm d 2)
    (h : α.compContinuousLinearMap (complexJ d) = α) :
    Model d →ₗ⋆[ℂ] Model d →ₗ[ℂ] ℂ where
  toFun v :=
    { toFun := hermitianPair α v
      map_add' := hermitianPair_add_right α v
      map_smul' := fun c w => hermitianPair_smul_right h c v w }
  map_add' v w := by ext z; exact hermitianPair_add_left α v w z
  map_smul' c v := by ext w; exact hermitianPair_smul_left α c v w

private theorem basis_sum (v : Model d) :
    (∑ i : Fin d, v i • basisVector d i) = v := by
  simpa [EuclideanSpace.basisFun_apply, basisVector, EuclideanSpace.single,
    PiLp.single_apply] using
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.sum_repr v

private theorem hermitianForm_coordinates (α : RealForm d 2)
    (h : α.compContinuousLinearMap (complexJ d) = α) (v w : Model d) :
    hermitianPair α v w = ∑ i : Fin d, ∑ j : Fin d,
      star (v i) * hermitianPair α (basisVector d i) (basisVector d j) * w j := by
  change hermitianForm α h v w = _
  conv_lhs => rw [← basis_sum v, ← basis_sum w]
  simp only [_root_.map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
    starRingEnd_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change w j * (star (v i) * hermitianPair α (basisVector d i) (basisVector d j)) = _
  ring

private def hermitianMatrix (α : RealForm d 2) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => hermitianPair α (basisVector d i) (basisVector d j)

open Matrix
open scoped ComplexOrder MatrixOrder

private theorem hermitianMatrix_posSemidef {α : RealForm d 2} (hα : SemipositiveForm α) :
    (hermitianMatrix α).PosSemidef := by
  classical
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    exact hermitianPair_symm hα.1 (basisVector d i) (basisVector d j)
  · intro x
    let v : Model d := WithLp.toLp 2 x
    have he : star x ⬝ᵥ (hermitianMatrix α *ᵥ x) = hermitianPair α v v := by
      rw [hermitianForm_coordinates α hα.1]
      simp [dotProduct, Matrix.mulVec, hermitianMatrix, Finset.mul_sum, mul_assoc, v]
    rw [he, Complex.nonneg_iff]
    refine ⟨by simpa only [hermitianPair, formB_apply] using hα.2 v, ?_⟩
    have hh := congrArg Complex.im (hermitianPair_symm hα.1 v v)
    change -(hermitianPair α v v).im = (hermitianPair α v v).im at hh
    linarith


private def matrixCovector (C : Matrix (Fin d) (Fin d) ℂ) (i : Fin d) :
    Model d →L[ℂ] ℂ :=
  (PiLp.proj 2 (fun _ : Fin d => ℂ) i).comp
    (Matrix.toEuclideanLin C).toContinuousLinearMap

private theorem matrixCovector_apply (C : Matrix (Fin d) (Fin d) ℂ)
    (i : Fin d) (v : Model d) : matrixCovector C i v = (C *ᵥ v.ofLp) i := rfl

/-- Every semipositive native form is a finite sum of genuine complex-covector forms. -/
theorem exists_rankOne_decomposition (α : RealForm d 2) (hα : SemipositiveForm α) :
    ∃ ℓ : Fin d → Model d →L[ℂ] ℂ, α = ∑ i, rankOneForm (ℓ i) := by
  classical
  obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (hermitianMatrix_posSemidef hα).nonneg
  refine ⟨matrixCovector C, ?_⟩
  ext z
  have hz : z = ![z 0,z 1] := by ext i; fin_cases i <;> rfl
  rw [hz, ContinuousAlternatingMap.sum_apply]
  have hp : hermitianPair α (z 0) (z 1) =
      ∑ i : Fin d, star (matrixCovector C i (z 0)) * matrixCovector C i (z 1) := by
    rw [hermitianForm_coordinates α hα.1]
    calc
      _ = star (z 0).ofLp ⬝ᵥ (hermitianMatrix α *ᵥ (z 1).ofLp) := by
        simp [dotProduct, Matrix.mulVec, hermitianMatrix, Finset.mul_sum, mul_assoc]
      _ = _ := by
        rw [hC, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose,
          ← Matrix.star_mulVec]
        rfl
  have him := congrArg Complex.im hp
  simpa only [hermitianPair, formB_apply, form_J hα.1, Complex.im_sum,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    rankOneForm_apply, sub_eq_add_neg, neg_mul] using him

private def pairedIndex {d k : ℕ} (I : Fin k → Fin d) :
    Fin (2 * k) → Fin (2 * d) := fun j =>
  ⟨2 * (I ⟨j.val / 2, by omega⟩).val + j.val % 2, by
    have := (I ⟨j.val / 2, by omega⟩).isLt
    omega⟩

private theorem pairedIndex_cons {d k : ℕ} (i : Fin d) (I : Fin k → Fin d) :
    pairedIndex (Fin.cons i I) =
      (Fin.addCases (pairedIndex (fun _ : Fin 1 => i)) (pairedIndex I)) ∘
        (finCongr (by omega : 2 + 2 * k = 2 * (k + 1))).symm := by
  funext j
  obtain ⟨j, rfl⟩ := (finCongr (by omega : 2 + 2*k = 2*(k+1))).surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    apply Fin.ext
    change 2 * (Fin.cons (α := fun _ : Fin (k+1) => Fin d) i I
      ⟨j.val / 2, by omega⟩).val + j.val % 2 =
      2 * i.val + j.val % 2
    have hz : (⟨j.val / 2, by omega⟩ : Fin (k+1)) = 0 :=
      Fin.ext (by simp only [Fin.val_zero]; exact Nat.div_eq_of_lt j.isLt)
    rw [hz, Fin.cons_zero]
  · rw [Fin.addCases_right]
    apply Fin.ext
    change 2 * (Fin.cons (α := fun _ : Fin (k+1) => Fin d) i I
      ⟨(2+j.val) / 2, by omega⟩).val + (2+j.val) % 2 =
      2 * (I ⟨j.val / 2, by omega⟩).val + j.val % 2
    have hs : (⟨(2+j.val) / 2, by omega⟩ : Fin (k+1)) =
        Fin.succ ⟨j.val / 2, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hs, Fin.cons_succ]
    omega

private theorem elementaryCovector_finCongr {d k m q : ℕ}
    (b : Module.Basis (Fin d) ℝ (Model k →L[ℝ] ℝ))
    (h : m = q) (I : Fin m → Fin d) :
    domDomCongr (finCongr h) (elementaryCovector b I) =
      elementaryCovector b (I ∘ (finCongr h).symm) := by
  subst q
  simp


private theorem mixedWedge_pairs {d : ℕ}
    (b : Module.Basis (Fin (2 * d)) ℝ (Model d →L[ℝ] ℝ))
    (k : ℕ) (I : Fin k → Fin d) :
    mixedWedge k (fun i => elementaryCovector b (pairedIndex (fun _ : Fin 1 => I i))) =
      elementaryCovector b (pairedIndex I) := by
  induction k with
  | zero =>
    ext v
    simp [mixedWedge, elementaryCovector_apply]
    rfl
  | succ k ih =>
    rw [mixedWedge, ih, elementaryCovector_wedge, elementaryCovector_finCongr]
    congr 1
    conv_rhs => rw [← Fin.cons_self_tail I]
    exact (pairedIndex_cons (I 0) (fun i => I i.succ)).symm

private theorem realDual_even (n : ℕ) (v : Model (n + 1)) (i : Fin (n + 1)) :
    (Kahler.realBasis n).toBasis.cDualBasis ⟨2*i.val, by omega⟩ v = (v i).re := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.dualBasis_apply]
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Kahler.realBasis_apply]
  simp [realFrame, basisVector, PiLp.inner_apply, apply_ite]

private theorem realDual_odd (n : ℕ) (v : Model (n + 1)) (i : Fin (n + 1)) :
    (Kahler.realBasis n).toBasis.cDualBasis ⟨2*i.val+1, by omega⟩ v = (v i).im := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  simp only [LinearMap.coe_toContinuousLinearMap', Module.Basis.dualBasis_apply]
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Kahler.realBasis_apply]
  have hq : (2*i.val+1) / 2 = i.val := by omega
  simp [realFrame, basisVector, PiLp.inner_apply, complexJ_apply, hq, apply_ite]

private def coordinateCovector (d : ℕ) (i : Fin d) : Model d →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : Fin d => ℂ) i

private theorem coordinate_pair (n : ℕ) (i : Fin (n + 1)) :
    rankOneForm (coordinateCovector (n + 1) i) =
      elementaryCovector (Kahler.realBasis n).toBasis.cDualBasis
        (pairedIndex (fun _ : Fin 1 => i)) := by
  ext z
  have hz : z = ![z 0,z 1] := by ext j; fin_cases j <;> rfl
  rw [hz, rankOneForm_apply]
  have hi : pairedIndex (fun _ : Fin 1 => i) =
      ![⟨2*i.val, by omega⟩,⟨2*i.val+1, by omega⟩] := by ext j; fin_cases j <;> rfl
  rw [hi, elementaryCovector_apply, Matrix.det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [realDual_even, realDual_even, realDual_odd, realDual_odd]
  change (z 0 i).re * (z 1 i).im - (z 0 i).im * (z 1 i).re = _
  ring

private theorem coordinate_mixed_top (n : ℕ) :
    topCoeff (n := n) rfl
      (mixedWedge (n + 1) (fun i => rankOneForm (coordinateCovector (n + 1) i))) = 1 := by
  simp_rw [coordinate_pair]
  rw [mixedWedge_pairs]
  have hi : pairedIndex (id : Fin (n + 1) → Fin (n + 1)) = id := by
    funext j
    apply Fin.ext
    change 2 * (j.val / 2) + j.val % 2 = j.val
    omega
  change topCoeff (n := n) rfl
    (elementaryCovector (Kahler.realBasis n).toBasis.cDualBasis (pairedIndex id)) = 1
  rw [hi, topCoeff, elementaryCovector_apply]
  have he : (show Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℝ from
      fun i j => (Kahler.realBasis n).toBasis.cDualBasis i (realFrame n _ rfl j)) = 1 := by
    ext i j
    rw [← Kahler.realBasis_apply n j]
    change (Kahler.realBasis n).toBasis.cDualBasis i ((Kahler.realBasis n).toBasis j) =
      if i = j then 1 else 0
    exact Module.Basis.cDualBasis_apply_self _ i j
  change Matrix.det (fun i j =>
    (Kahler.realBasis n).toBasis.cDualBasis i (realFrame n _ rfl j)) = 1
  rw [he, Matrix.det_one]

/-- Pullback preserves the same native mixed-wedge recursion. -/
theorem mixedWedge_comp {k : ℕ} (α : Fin k → RealForm d 2) (L : Model d →L[ℝ] Model d) :
    (mixedWedge k α).compContinuousLinearMap L =
      mixedWedge k (fun i => (α i).compContinuousLinearMap L) := by
  induction k with
  | zero => exact DifferentialForm.constOfIsEmpty_compContinuousLinearMap _ _
  | succ k ih =>
    rw [mixedWedge, mixedWedge, DifferentialForm.domDomCongr_compContinuousLinearMap,
      DifferentialForm.wedge_product_compContinuousLinearMap, ih]


private theorem rankOneForm_comp (ℓ : Model d →L[ℂ] ℂ)
    (L : Model d →L[ℂ] Model d) :
    rankOneForm (ℓ.comp L) = (rankOneForm ℓ).compContinuousLinearMap (L.restrictScalars ℝ) := by
  ext z
  have hz : z = ![z 0,z 1] := by ext i; fin_cases i <;> rfl
  rw [hz, rankOneForm_apply]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have he : (L.restrictScalars ℝ) ∘ ![z 0,z 1] = ![L (z 0),L (z 1)] := by
    ext i; fin_cases i <;> rfl
  rw [he, rankOneForm_apply]
  rfl

private theorem topCoeff_comp_linear {n : ℕ} (α : RealForm (n + 1) (2 * (n + 1)))
    (L : Model (n + 1) →L[ℝ] Model (n + 1)) :
    topCoeff rfl (α.compContinuousLinearMap L) = LinearMap.det L.toLinearMap * topCoeff rfl α := by
  exact AlternatingMap.map_linearMap_eq_det_mul (Kahler.realBasis n).toBasis
    α.toAlternatingMap L.toLinearMap (realFrame n _ rfl)

private theorem matrix_covectors_mixed_top (n : ℕ)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    topCoeff (n := n) rfl (mixedWedge (n + 1) (fun i => rankOneForm (matrixCovector C i))) =
      Complex.normSq (Matrix.det C) := by
  let L : Model (n + 1) →L[ℂ] Model (n + 1) :=
    (Matrix.toEuclideanLin C).toContinuousLinearMap
  have he (i : Fin (n + 1)) : matrixCovector C i = (coordinateCovector (n + 1) i).comp L := rfl
  simp_rw [he, rankOneForm_comp]
  rw [← mixedWedge_comp, topCoeff_comp_linear, coordinate_mixed_top, mul_one]
  change LinearMap.det ((Matrix.toEuclideanLin C).restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  congr 1
  exact LinearMap.det_toLpLin 2 C

/-- The full rank-one mixed wedge is the squared complex determinant, also at singular rank. -/
theorem rankOne_mixed_top (n : ℕ) (ℓ : Fin (n + 1) → Model (n + 1) →L[ℂ] ℂ) :
    topCoeff (n := n) rfl (mixedWedge (n + 1) (fun i => rankOneForm (ℓ i))) =
      Complex.normSq (Matrix.det (fun i j => ℓ i (basisVector (n + 1) j))) := by
  classical
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun i j => ℓ i (basisVector (n + 1) j)
  have he (i : Fin (n + 1)) : ℓ i = matrixCovector C i := by
    ext v
    rw [matrixCovector_apply]
    conv_lhs => rw [← basis_sum v]
    simp [C, Matrix.mulVec, dotProduct, mul_comm]
  simp_rw [he]
  convert matrix_covectors_mixed_top n C using 1
  congr 2
  ext i j
  simp [matrixCovector_apply, Matrix.mulVec, dotProduct, basisVector]

/-- The complete native rank-one construction and determinant normalization. -/
theorem rank_one_contract : RankOneContract :=
  ⟨fun _ α hα => exists_rankOne_decomposition α hα, rankOne_mixed_top⟩


/-- Finite sums expand in each factor of the existing native mixed wedge. -/
theorem mixedWedge_sum {k q : ℕ} (α : Fin k → Fin q → RealForm d 2) :
    mixedWedge k (fun i => ∑ j, α i j) =
      ∑ f : Fin k → Fin q, mixedWedge k (fun i => α i (f i)) := by
  classical
  induction k with
  | zero => simp [mixedWedge]
  | succ k ih =>
    rw [mixedWedge, ih]
    have hs := (Fin.consEquiv (fun _ : Fin (k + 1) => Fin q)).sum_comp
      (fun f => mixedWedge (k + 1) (fun i => α i (f i)))
    rw [← hs, Fintype.sum_prod_type]
    have hw : wedgeProduct (m := 2) (n := 2*k) (∑ j, α 0 j)
        (∑ f : Fin k → Fin q, mixedWedge k (fun i => α i.succ (f i)))
        (ContinuousLinearMap.mul ℝ ℝ) =
        ∑ j, ∑ f : Fin k → Fin q,
          (α 0 j ∧[ℝ] mixedWedge k (fun i => α i.succ (f i))) := by
      rw [← wedge_productL_apply]
      simp only [_root_.map_sum, _root_.sum_apply]
      exact Finset.sum_comm
    rw [hw, domDomCongr_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [domDomCongr_sum]
    apply Finset.sum_congr rfl
    intro f _
    rfl

/-- Arbitrary distinct semipositive factors have nonnegative literal mixed mass. -/
theorem mixed_top_nonneg (n : ℕ) (α : Fin (n + 1) → RealForm (n + 1) 2)
    (hα : ∀ i, SemipositiveForm (α i)) :
    0 ≤ topCoeff (n := n) rfl (mixedWedge (n + 1) α) := by
  classical
  choose ℓ hℓ using fun i => exists_rankOne_decomposition (α i) (hα i)
  have he : α = fun i => ∑ j, rankOneForm (ℓ i j) := funext hℓ
  rw [he, mixedWedge_sum]
  change 0 ≤ (∑ f : Fin (n + 1) → Fin (n + 1),
    mixedWedge (n + 1) (fun i => rankOneForm (ℓ i (f i)))) (realFrame n _ rfl)
  rw [ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_nonneg
  intro f _
  change 0 ≤ topCoeff (n := n) rfl (mixedWedge (n + 1) (fun i => rankOneForm (ℓ i (f i))))
  rw [rankOne_mixed_top]
  exact Complex.normSq_nonneg _

private theorem mixed_cons_trace {n : ℕ} (β : RealForm (n + 1) 2)
    (α : Fin n → RealForm (n + 1) 2) :
    topCoeff (n := n) rfl (mixedWedge (n + 1) (Fin.cons β α)) =
      weightedTrace (mixedWedge n α) β := by
  simp only [mixedWedge, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- A mixed wedge of distinct semipositive factors is a native positive weight. -/
theorem positiveWeight_mixed {n : ℕ} (α : Fin n → RealForm (n + 1) 2)
    (hα : ∀ i, SemipositiveForm (α i)) : PositiveWeight (mixedWedge n α) := by
  refine ⟨mixedWedge_comp_complexJ α (fun i => (hα i).1), fun β hJ hp => ?_⟩
  rw [← mixed_cons_trace]
  apply mixed_top_nonneg
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨hJ,hp⟩
  · exact hα j

/-- Smooth ddC is J-invariant as an equality of native forms. -/
theorem ddC_comp_complexJ {u : Model d → ℝ} {x : Model d}
    (hu : ContDiffAt ℝ ∞ u x) :
    (ddC u x).compContinuousLinearMap (complexJ d) = ddC u x := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  change ddC u x ((complexJ d) ∘ ![v 0,v 1]) = ddC u x ![v 0,v 1]
  have he : (complexJ d) ∘ ![v 0,v 1] =
      ![complexJ d (v 0),complexJ d (v 1)] := by ext i; fin_cases i <;> rfl
  rw [he, ddC_complexJ hu]


/-- The Euclidean reference form is J-invariant in its original real model. -/
theorem omega_comp_complexJ (d : ℕ) :
    (omega d).compContinuousLinearMap (complexJ d) = omega d := by
  rw [omega, compContinuousLinearMap_smul]
  congr 1
  exact ddC_comp_complexJ ((contDiff_id.norm_sq ℝ).contDiffAt)

private theorem euclidean_hermitian (v w : Model d) :
    inner ℝ (complexJ d v) (complexJ d w) = inner ℝ v w := by
  simp [PiLp.inner_apply, Complex.inner, complexJ_apply, Complex.mul_re, Complex.mul_im]

private theorem omega_apply (v w : Model d) :
    omega d ![v,w] = inner ℝ (complexJ d v) w := by
  rw [omega, ContinuousAlternatingMap.smul_apply, ddC_apply, fderiv_norm_sq]
  have hh : fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model d))) 0 = 2 • innerSL ℝ :=
    (2 • innerSL ℝ (E := Model d)).fderiv
  rw [hh]
  simp only [two_smul, _root_.add_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (-((inner ℝ v (complexJ d w) + inner ℝ v (complexJ d w)) -
    (inner ℝ w (complexJ d v) + inner ℝ w (complexJ d v))) / 2) = _
  have h := euclidean_hermitian v (complexJ d w)
  rw [complexJ_complexJ, inner_neg_right] at h
  rw [← h, real_inner_comm w (complexJ d v)]
  ring

private theorem mixedWedge_const (α : RealForm d 2) (k : ℕ) :
    mixedWedge k (fun _ => α) = Kahler.wedgePower α k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mixedWedge, Kahler.wedgePower, ih]

/-- The existing native Kähler normalization gives the literal factorial reference mass. -/
theorem omega_mixed_top (n : ℕ) :
    topCoeff (n := n) rfl (mixedWedge (n + 1) (fun _ => omega (n + 1))) =
      ((n + 1).factorial : ℝ) := by
  let g : Kahler.LocalMetric n ⊤ := Semipositive.metricOfField
    (fun _ => (innerSL ℝ : Model (n + 1) →L[ℝ] Model (n + 1) →L[ℝ] ℝ))
    contDiffOn_const (fun _ _ v w => (real_inner_comm v w).symm)
    (fun _ _ v hv => real_inner_self_pos.mpr hv)
  have hg : Kahler.Hermitian g := fun _ _ => euclidean_hermitian
  have he : Kahler.fundamentalForm g 0 = omega (n + 1) := by
    ext z
    have hz : z = ![z 0,z 1] := by ext i; fin_cases i <;> rfl
    rw [hz, Kahler.fundamentalForm_apply hg (Set.mem_univ _), omega_apply]
    rfl
  have hd : Kahler.density g 0 = 1 := by
    have h := Kahler.density_eq_det_normalizingEquiv g 0
      (LinearEquiv.refl ℂ (Model (n + 1))) (fun _ _ => rfl)
    simpa using h
  rw [mixedWedge_const, ← he, Kahler.topCoeff_wedgePower hg (Set.mem_univ _), hd, mul_one]

private theorem diagonal_abs_le (β : RealForm d 2) (w : Model d) :
    |β ![w,complexJ d w]| ≤ ‖β‖ * ‖w‖ ^ 2 := by
  have h := β.le_opNorm ![w,complexJ d w]
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, norm_complexJ, Real.norm_eq_abs, pow_two, mul_assoc] using h

/-- Every native positive mixed weight controls J-invariant forms by their actual norm. -/
theorem abs_weightedTrace_le {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hp : PositiveWeight T) {β : RealForm (n + 1) 2}
    (hβ : β.compContinuousLinearMap (complexJ (n + 1)) = β) :
    |weightedTrace T β| ≤ ‖β‖ * weightedTrace T (omega (n + 1)) := by
  have hplus : 0 ≤ weightedTrace T (‖β‖ • omega (n + 1) + β) := by
    apply hp.2
    · simp [compContinuousLinearMap_add, compContinuousLinearMap_smul,
        omega_comp_complexJ, hβ]
    · intro w
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, omega_diagonal]
      have h := (abs_le.mp (diagonal_abs_le β w)).1
      linarith
  have hminus : 0 ≤ weightedTrace T (‖β‖ • omega (n + 1) + (-1 : ℝ) • β) := by
    apply hp.2
    · rw [compContinuousLinearMap_add, compContinuousLinearMap_smul,
        compContinuousLinearMap_smul, omega_comp_complexJ, hβ]
    · intro w
      simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul, omega_diagonal]
      have h := (abs_le.mp (diagonal_abs_le β w)).2
      linarith
  rw [weightedTrace_add, weightedTrace_smul] at hplus
  rw [weightedTrace_add, weightedTrace_smul, weightedTrace_smul] at hminus
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The entire distinct-factor cone and normalization family. -/
theorem mixed_cone_contract : MixedConeContract := by
  intro n
  refine ⟨⟨omega_comp_complexJ _, fun w => ?_⟩, omega_diagonal, omega_mixed_top n,
    mixed_top_nonneg n, fun α hα => ⟨positiveWeight_mixed α hα, fun _ hβ =>
      abs_weightedTrace_le (positiveWeight_mixed α hα) hβ⟩⟩
  rw [omega_diagonal]
  positivity


private def castDegree {k l : ℕ} (h : k = l) (α : RealForm d k) : RealForm d l :=
  domDomCongr (finCongr h) α

private theorem castDegree_trans {k l m : ℕ} (h : k = l) (h' : l = m)
    (α : RealForm d k) : castDegree h' (castDegree h α) = castDegree (h.trans h') α := by
  subst l
  subst m
  rfl

private theorem castDegree_wedge_right {m k l : ℕ} (h : k = l)
    (α : RealForm d m) (β : RealForm d k) :
    castDegree (congrArg (fun j => m + j) h) (α ∧[ℝ] β) = α ∧[ℝ] castDegree h β := by
  subst l
  rfl

private def prepend {k : ℕ} (α : RealForm d 2) (T : RealForm d (2 * k)) :
    RealForm d (2 * (k + 1)) := castDegree (by omega) (α ∧[ℝ] T)

private theorem prepend_assoc {k : ℕ} (α β : RealForm d 2)
    (T : RealForm d (2 * k)) : prepend α (prepend β T) =
      castDegree (by omega : (2 + 2) + 2 * k = 2 * ((k + 1) + 1)) ((α ∧[ℝ] β) ∧[ℝ] T) := by
  have h := wedge_mul_assoc α β T
  have he : (Fin.finAssoc (m := 2) (n := 2) (p := 2*k)).symm =
      finCongr (by omega : 2 + (2 + 2*k) = (2 + 2) + 2*k) := by ext i; rfl
  rw [he] at h
  change castDegree _ (α ∧[ℝ] (β ∧[ℝ] T)) = ((α ∧[ℝ] β) ∧[ℝ] T) at h
  dsimp only [prepend]
  rw [← castDegree_wedge_right, castDegree_trans, ← h, castDegree_trans]

private theorem prepend_comm {k : ℕ} (α β : RealForm d 2)
    (T : RealForm d (2 * k)) : prepend α (prepend β T) = prepend β (prepend α T) := by
  rw [prepend_assoc, prepend_assoc]
  have hab : (α ∧[ℝ] β) = (β ∧[ℝ] α) := by
    have h := wedge_antisymm α β
    have he : (Fin.finAddCongr (m := 2) (n := 2)) = Equiv.refl (Fin 4) := by ext i; rfl
    norm_num [he] at h
    exact h
  rw [hab]

/-- Removing any one two-form factor gives the same native trace, with no sign. -/
private theorem mixedWedge_extract {k : ℕ} (α : Fin (k + 1) → RealForm d 2) (i : Fin (k + 1)) :
    mixedWedge (k + 1) α = prepend (α i) (mixedWedge k (fun j => α (i.succAbove j))) := by
  induction k with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega)
    subst i
    rfl
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change prepend (α 0) (mixedWedge (k + 1) (fun l => α l.succ)) = _
      rw [ih _ j, prepend_comm]
      congr 1
      change mixedWedge (k + 1)
        (Fin.cons (α 0) (fun l => α (j.succAbove l).succ)) = _
      congr 1
      ext l
      refine Fin.cases ?_ (fun m => ?_) l
      · simp [Fin.succAbove_ne_zero_zero]
      · simp [Fin.succ_succAbove_succ]

private theorem ddC_zero_off_support {χ : Model d → ℝ} {x : Model d}
    (hx : x ∉ tsupport χ) : ddC χ x = 0 := by
  rw [ddC_congr (notMem_tsupport_iff_eventuallyEq.mp hx)]
  simpa [ddC] using (alternatizeUncurryFinCLM (n := 1) ℝ (Model d) ℝ).map_zero

private theorem trace_zero {n : ℕ} (T : RealForm (n + 1) (2 * n)) : weightedTrace T 0 = 0 := by
  simp [weightedTrace, topCoeff, ← wedge_productL_apply]

/-- Smooth compact tests have a strictly positive uniform bound on their actual ddC. -/
theorem exists_ddC_bound {χ : Model d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) : ∃ M : ℝ, 0 < M ∧ ∀ x, ‖ddC χ x‖ ≤ M := by
  have hsub : tsupport (ddC χ) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra h
    exact hx (ddC_zero_off_support h)
  have hcompact := hc.of_isClosed_subset (isClosed_tsupport (ddC χ)) hsub
  have hd : ContDiff ℝ ∞ (ddC χ) := contDiffOn_univ.mp
    (contDiffOn_ddC isOpen_univ hχ.contDiffOn)
  obtain ⟨C,hC⟩ := hd.continuous.bounded_above_of_compact_support hcompact
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x => (hC x).trans (le_max_left _ _)⟩


/-- The active factor is exactly the native trace against the omitted-factor weight. -/
theorem stageDensity_eq_trace {n : ℕ} (u : Fin (n + 1) → Model (n + 1) → ℝ)
    (i : Fin (n + 1)) (x : Model (n + 1)) :
    stageDensity u i.val x = weightedTrace (stageWeight u i x) (ddC (u i) x) := by
  change topCoeff (n := n) rfl (mixedWedge (n + 1) (fun j => stageForm u i.val j x)) = _
  rw [mixedWedge_extract _ i]
  have hi : stageForm u i.val i x = ddC (u i) x := by simp [stageForm]
  rw [hi]
  rfl

/-- Advancing the stage replaces only its active factor by the reference form. -/
theorem stageDensity_succ_eq_trace {n : ℕ} (u : Fin (n + 1) → Model (n + 1) → ℝ)
    (i : Fin (n + 1)) (x : Model (n + 1)) :
    stageDensity u (i.val + 1) x = weightedTrace (stageWeight u i x) (omega (n + 1)) := by
  change topCoeff (n := n) rfl (mixedWedge (n + 1) (fun j => stageForm u (i.val + 1) j x)) = _
  rw [mixedWedge_extract _ i]
  have hi : stageForm u (i.val + 1) i x = omega (n + 1) := by simp [stageForm]
  rw [hi]
  have he : (fun j => stageForm u (i.val + 1) (i.succAbove j) x) =
      (fun j => stageForm u i.val (i.succAbove j) x) := by
    funext j
    have hn : (i.succAbove j).val ≠ i.val := by
      intro h
      exact Fin.succAbove_ne i j (Fin.ext h)
    simp only [stageForm]
    split_ifs <;> first | rfl | omega
  rw [he]
  rfl

/-- The final stage is the existing factorial-normalized reference mass. -/
theorem stageDensity_last {n : ℕ} (u : Fin (n + 1) → Model (n + 1) → ℝ)
    (x : Model (n + 1)) : stageDensity u (n + 1) x = ((n + 1).factorial : ℝ) := by
  have he : stageForm u (n + 1) = fun _ _ => omega (n + 1) := by
    funext i y
    simp [stageForm, i.isLt]
  change topCoeff (n := n) rfl (mixedWedge (n + 1) (fun i => stageForm u (n + 1) i x)) = _
  rw [he, omega_mixed_top]

private theorem stageForm_smooth {n : ℕ} {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {u : Fin (n + 1) → Model (n + 1) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω)
    (j : ℕ) (i : Fin (n + 1)) : ContDiffOn ℝ ∞ (stageForm u j i) Ω := by
  change ContDiffOn ℝ ∞ (fun x => if i.val < j then omega (n + 1) else ddC (u i) x) Ω
  split_ifs
  · exact contDiffOn_const
  · exact contDiffOn_ddC hΩ (hu i)

private theorem stageForm_closed {n : ℕ} {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {u : Fin (n + 1) → Model (n + 1) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω)
    (j : ℕ) (i : Fin (n + 1)) {x : Model (n + 1)} (hx : x ∈ Ω) :
    _root_.extDeriv (stageForm u j i) x = 0 := by
  change _root_.extDeriv (fun x => if i.val < j then omega (n + 1) else ddC (u i) x) x = 0
  split_ifs
  · simpa [_root_.extDeriv] using
      (alternatizeUncurryFinCLM (n := 2) ℝ (Model (n + 1)) ℝ).map_zero
  · exact extDeriv_ddC hΩ (hu i) hx

private theorem stageForm_semipositive {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {u : Fin (n + 1) → Model (n + 1) → ℝ}
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) (hp : ∀ i, IsPSHOn (u i) Ω)
    (j : ℕ) (i : Fin (n + 1)) {x : Model (n + 1)} (hx : x ∈ Ω) :
    SemipositiveForm (stageForm u j i x) := by
  dsimp only [stageForm]
  split_ifs
  · exact (mixed_cone_contract n).1
  · exact ⟨ddC_comp_complexJ ((hu i).contDiffAt (hΩ.mem_nhds hx)),hp i x hx⟩

/-- All stages have genuine pointwise nonnegative density on the smooth psh domain. -/
theorem stageDensity_nonneg {n : ℕ} {Ω : Set (Model (n + 1))} (hΩ : IsOpen Ω)
    {u : Fin (n + 1) → Model (n + 1) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω)
    (hp : ∀ i, IsPSHOn (u i) Ω) (j : ℕ) {x : Model (n + 1)} (hx : x ∈ Ω) :
    0 ≤ stageDensity u j x := mixed_top_nonneg n _ (fun i => stageForm_semipositive hΩ hu hp j i hx)


private theorem radius_pos (n j : ℕ) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    0 < radius n r R j := by unfold radius; positivity

private theorem radius_lt_succ (n j : ℕ) {r R : ℝ} (hR : r < R) :
    radius n r R j < radius n r R (j + 1) := by
  unfold radius
  apply add_lt_add_of_le_of_lt le_rfl
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (n + 1 : ℝ))).mpr
  apply mul_lt_mul_of_pos_left _ (sub_pos.mpr hR)
  exact_mod_cast Nat.lt_succ_self j

private theorem radius_mono (n : ℕ) {r R : ℝ} (hR : r ≤ R) {j k : ℕ} (h : j ≤ k) :
    radius n r R j ≤ radius n r R k := by
  unfold radius
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (sub_nonneg.mpr hR)

private theorem radius_zero (n : ℕ) (r R : ℝ) : radius n r R 0 = r := by simp [radius]
private theorem radius_last (n : ℕ) (r R : ℝ) : radius n r R (n + 1) = R := by
  simp only [radius, Nat.cast_add, Nat.cast_one]
  rw [mul_div_cancel_right₀ _ (by positivity : (n : ℝ) + 1 ≠ 0)]
  ring

/-- The finite family of nested geometry-only tests. -/
def stageCutoff (n : ℕ) (a : Model (n + 1)) (r R : ℝ) (hr : 0 < r) (hR : r < R)
    (i : Fin (n + 1)) : ContDiffBump a where
  rIn := radius n r R i.val
  rOut := radius n r R (i.val + 1)
  rIn_pos := radius_pos n i.val hr hR
  rIn_lt_rOut := radius_lt_succ n i.val hR

private theorem finite_chain_product {n : ℕ} (c : Fin n → ℝ) (I : Fin (n + 1) → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hstep : ∀ i : Fin n, I i.castSucc ≤ c i * I i.succ) :
    I 0 ≤ (∏ i, c i) * I (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (fun i => c i.succ) (fun i => I i.succ)
      (fun i => hc i.succ) (fun i => hstep i.succ)
    calc
      I 0 ≤ c 0 * I 1 := hstep 0
      _ ≤ c 0 * ((∏ i : Fin n, c i.succ) * I (Fin.last (n + 1))) :=
        mul_le_mul_of_nonneg_left ht (hc 0)
      _ = _ := by rw [Fin.prod_univ_succ]; ring


/-- Geometry-first finite cutoffs give the full dimension-independent local C0 mass bound. -/
theorem local_mass_contract : LocalMassContract := by
  classical
  intro n a r R hr hR
  let χ := stageCutoff n a r R hr hR
  choose M hM hdd using fun i => exists_ddC_bound (χ i).contDiff (χ i).hasCompactSupport
  have hsχ (i) : tsupport (χ i) = Metric.closedBall a (radius n r R (i.val + 1)) :=
    (χ i).tsupport_eq
  have hsmall (i) : tsupport (χ i) ⊆ Metric.closedBall a R := by
    rw [hsχ]
    apply Metric.closedBall_subset_closedBall
    calc
      _ ≤ radius n r R (n + 1) := radius_mono n hR.le (Nat.succ_le_iff.mpr i.isLt)
      _ = R := radius_last n r R
  have hnested (i j : Fin (n + 1)) (hij : i.val + 1 = j.val)
      (x) (hx : x ∈ tsupport (χ i)) : χ j x = 1 := by
    apply (χ j).one_of_mem_closedBall
    change x ∈ Metric.closedBall a (radius n r R j.val)
    rw [← hij, ← hsχ i]
    exact hx
  have hfin : volume (Metric.closedBall a R) < ⊤ := (isCompact_closedBall a R).measure_lt_top
  have hvol : 0 < (volume (Metric.closedBall a R)).toReal := by
    apply ENNReal.toReal_pos (ne_of_gt ?_) hfin.ne
    exact (Metric.isOpen_ball.measure_pos volume
      ⟨a, Metric.mem_ball_self (hr.trans hR)⟩).trans_le
        (measure_mono Metric.ball_subset_closedBall)
  refine ⟨χ,M,fun _ => ⟨rfl,rfl⟩,fun i => ⟨hM i,(χ i).contDiff,
    (χ i).hasCompactSupport,hsχ i,fun _ => ⟨(χ i).nonneg,(χ i).le_one⟩,
    fun _ hx => (χ i).one_of_mem_closedBall hx,hdd i⟩,hnested,hfin,hvol,?_⟩
  intro Ω hΩ hs u A hu hp hA huA
  have hsΩ (i) : tsupport (χ i) ⊆ Ω := (hsmall i).trans hs
  have hpos (j : ℕ) (x) (hx : x ∈ Ω) : 0 ≤ stageDensity u j x :=
    stageDensity_nonneg hΩ hu hp j hx
  have hweight (i) (x) (hx : x ∈ Ω) : PositiveWeight (stageWeight u i x) :=
    positiveWeight_mixed _ (fun j => stageForm_semipositive hΩ hu hp i.val (i.succAbove j) hx)
  have H (i : Fin (n + 1)) := local_ddC_transfer hΩ
    (T := stageWeight u i)
    (contDiffOn_mixedField (fun j => stageForm_smooth hΩ hu i.val (i.succAbove j)))
    (fun _ hx => extDeriv_mixedField_eq_zero hΩ
      (fun j => stageForm_smooth hΩ hu i.val (i.succAbove j))
      (fun j _ hy => stageForm_closed hΩ hu i.val (i.succAbove j) hy) hx)
    (fun _ hx => (hweight i _ hx).1)
    (hu i) (χ i).contDiff (χ i).hasCompactSupport (hsΩ i)
  have hi (i) : Integrable (fun x => χ i x * stageDensity u i.val x) := by
    simpa only [stageDensity_eq_trace] using (H i).1
  have hiR (i) := (H i).2.2.1
  have he (i) : (∫ x, χ i x * stageDensity u i.val x) =
      ∫ x, u i x * weightedTrace (stageWeight u i x) (ddC (χ i) x) := by
    simpa only [stageDensity_eq_trace] using (H i).2.2.2.2.2
  have hχpos (i) (x) : 0 ≤ χ i x * stageDensity u i.val x := by
    by_cases hx : x ∈ tsupport (χ i)
    · exact mul_nonneg (χ i).nonneg (hpos i.val x (hsΩ i hx))
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hball (x) (hx : x ∈ Metric.ball a r) :
      χ 0 x * stageDensity u 0 x = stageDensity u 0 x := by
    have h1 : χ 0 x = 1 := (χ 0).one_of_mem_closedBall (by
      change x ∈ Metric.closedBall a (radius n r R 0)
      rw [radius_zero]
      exact Metric.ball_subset_closedBall hx)
    rw [h1, one_mul]
  have hiBall : IntegrableOn (stageDensity u 0) (Metric.ball a r) volume :=
    (hi 0).integrableOn.congr (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet hball)
  have hfirst : (∫ x in Metric.ball a r, stageDensity u 0 x) ≤
      ∫ x, χ 0 x * stageDensity u 0 x := by
    calc
      _ = ∫ x in Metric.ball a r, χ 0 x * stageDensity u 0 x := by
        apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
        intro x hx
        exact (hball x hx).symm
      _ ≤ _ := setIntegral_le_integral (hi 0) (Filter.Eventually.of_forall (hχpos 0))
  have htrace (i) (x) (hx : x ∈ Ω) :
      |weightedTrace (stageWeight u i x) (ddC (χ i) x)| ≤
        M i * stageDensity u (i.val + 1) x := by
    have ht := abs_weightedTrace_le (β := ddC (χ i) x) (hweight i x hx)
      (ddC_comp_complexJ (χ i).contDiff.contDiffAt)
    rw [← stageDensity_succ_eq_trace] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (hdd i x) (hpos (i.val + 1) x hx))
  have hstep (i j : Fin (n + 1)) (hij : i.val + 1 = j.val) :
      (∫ x, χ i x * stageDensity u i.val x) ≤
        A i * M i * ∫ x, χ j x * stageDensity u j.val x := by
    rw [he, ← integral_const_mul]
    apply integral_mono (hiR i) ((hi j).const_mul (A i * M i))
    intro x
    change u i x * weightedTrace (stageWeight u i x) (ddC (χ i) x) ≤
      (A i * M i) * (χ j x * stageDensity u j.val x)
    by_cases hx : x ∈ tsupport (χ i)
    · rw [hnested i j hij x hx, one_mul]
      have ht := htrace i x (hsΩ i hx)
      rw [hij] at ht
      calc
        _ ≤ |u i x * weightedTrace (stageWeight u i x) (ddC (χ i) x)| := le_abs_self _
        _ = |u i x| * |weightedTrace (stageWeight u i x) (ddC (χ i) x)| := abs_mul _ _
        _ ≤ A i * |weightedTrace (stageWeight u i x) (ddC (χ i) x)| :=
          mul_le_mul_of_nonneg_right (huA i x (hsmall i hx)) (abs_nonneg _)
        _ ≤ A i * (M i * stageDensity u j.val x) := mul_le_mul_of_nonneg_left ht (hA i)
        _ = _ := by ring
    · rw [ddC_zero_off_support hx, trace_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (hA i) (hM i).le) (hχpos j x)
  have hzero (x) (hx : x ∉ Metric.closedBall a R) :
      u (Fin.last n) x * weightedTrace (stageWeight u (Fin.last n) x)
        (ddC (χ (Fin.last n)) x) = 0 := by
    rw [ddC_zero_off_support (fun h => hx (hsmall _ h)),trace_zero,mul_zero]
  have hnorm (x) (hx : x ∈ Metric.closedBall a R) :
      ‖u (Fin.last n) x * weightedTrace (stageWeight u (Fin.last n) x)
        (ddC (χ (Fin.last n)) x)‖ ≤ A (Fin.last n) * M (Fin.last n) *
          ((n + 1).factorial : ℝ) := by
    have ht := htrace (Fin.last n) x (hs hx)
    rw [Fin.val_last,stageDensity_last] at ht
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _ ≤ A (Fin.last n) * |weightedTrace (stageWeight u (Fin.last n) x)
          (ddC (χ (Fin.last n)) x)| :=
        mul_le_mul_of_nonneg_right (huA _ x hx) (abs_nonneg _)
      _ ≤ A (Fin.last n) * (M (Fin.last n) * ((n + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left ht (hA _)
      _ = _ := by ring
  have hlast : (∫ x, χ (Fin.last n) x * stageDensity u n x) ≤
      A (Fin.last n) * M (Fin.last n) * ((n + 1).factorial : ℝ) *
        (volume (Metric.closedBall a R)).toReal := by
    change (∫ x, χ (Fin.last n) x * stageDensity u (Fin.last n).val x) ≤ _
    rw [he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs,measureReal_def] using
        norm_setIntegral_le_of_norm_le_const hfin hnorm)
  refine ⟨fun j _ x hx => hpos j x hx,stageDensity_last u,hiBall,
    fun i => ⟨hi i,hiR i,he i⟩,hfirst,hstep,hlast,?_⟩
  let I : Fin (n + 1 + 1) → ℝ := Fin.snoc
    (fun i : Fin (n + 1) => ∫ x, χ i x * stageDensity u i.val x)
    (((n + 1).factorial : ℝ) * (volume (Metric.closedBall a R)).toReal)
  have hchain : ∀ i : Fin (n + 1), I i.castSucc ≤ (A i * M i) * I i.succ := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [I,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,Fin.val_last,mul_assoc]
        using hlast
    · simpa only [I,Fin.snoc_castSucc,Fin.succ_castSucc] using
        hstep j.castSucc j.succ (by simp)
  have hb := finite_chain_product (fun i => A i * M i) I
    (fun i => mul_nonneg (hA i) (hM i).le) hchain
  have hi0 : I 0 = ∫ x, χ 0 x * stageDensity u 0 x := by simp [I]
  rw [hi0,show I (Fin.last (n + 1)) =
    ((n + 1).factorial : ℝ) * (volume (Metric.closedBall a R)).toReal by simp [I]] at hb
  refine hfirst.trans (hb.trans_eq ?_)
  rw [Finset.prod_mul_distrib]
  ring

/-- The complete finite-rank, mixed-cone, and geometry-first local mass family. -/
theorem full_contract : FullContract :=
  ⟨rank_one_contract,mixed_cone_contract,local_mass_contract⟩


/-- The actual Hessian of a covector squared norm is constant, with coefficient two. -/
theorem ddC_covector_norm_sq (ℓ : Model d →L[ℂ] ℂ) (x : Model d) :
    ddC (fun y => ‖ℓ y‖ ^ 2) x = (2 : ℝ) • rankOneForm ℓ := by
  have he : ddC (fun y => ‖ℓ y‖ ^ 2) x = ddC (fun y => ‖ℓ y‖ ^ 2) 0 := by
    ext z
    have hz : z = ![z 0,z 1] := by ext i; fin_cases i <;> rfl
    rw [hz,ddC_apply,ddC_apply,norm_sq_covector_hessian,norm_sq_covector_hessian]
  rw [he,rankOneForm,smul_smul]
  norm_num

/-- Scaling each distinct factor scales its native mixed wedge by the literal product. -/
theorem mixedWedge_smul {k : ℕ} (c : Fin k → ℝ) (α : Fin k → RealForm d 2) :
    mixedWedge k (fun i => c i • α i) = (∏ i, c i) • mixedWedge k α := by
  induction k with
  | zero => simp [mixedWedge]
  | succ k ih =>
    rw [mixedWedge,ih,smul_wedge,wedge_smul,smul_smul,domDomCongr_smul,
      Fin.prod_univ_succ]
    rfl

end DifferentialGeometry.ComplexDifferential.MixedLocalMass
