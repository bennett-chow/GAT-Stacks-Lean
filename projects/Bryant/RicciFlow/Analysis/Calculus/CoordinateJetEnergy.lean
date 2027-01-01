/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.FiniteSquareEnergy
import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter

/-! # Actual coordinate jet energies and their next-order gradient bound -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- One actual iterated Frechet derivative evaluated in an orthonormal basis. -/
def coordinateJetComponent (e : OrthonormalBasis ι ℝ E) (k : ℕ)
    (f : E → ℝ) (v : Fin k → ι) (x : E) : ℝ :=
  iteratedFDeriv ℝ k f x (fun i => e (v i))

/-- The squared Hilbert-Schmidt energy of the actual k-th spatial derivative. -/
def coordinateJetEnergy (e : OrthonormalBasis ι ℝ E) (k : ℕ) (f : E → ℝ) (x : E) : ℝ :=
  ∑ v : Fin k → ι, coordinateJetComponent e k f v x ^ 2

/-- Order-zero energy is the actual scalar square. -/
theorem coordinateJetEnergy_zero (e : OrthonormalBasis ι ℝ E) (f : E → ℝ) (x : E) :
    coordinateJetEnergy e 0 f x = f x ^ 2 := by
  simp [coordinateJetEnergy, coordinateJetComponent, iteratedFDeriv_zero_apply]

/-- Differentiating an actual coordinate jet appends the actual direction
as the first argument of the next Frechet derivative. -/
theorem fderiv_coordinateJetComponent_apply (e : OrthonormalBasis ι ℝ E) (k : ℕ)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ (k + 1) f x) (v : Fin k → ι) (z : E) :
    fderiv ℝ (coordinateJetComponent e k f v) x z =
      iteratedFDeriv ℝ (k + 1) f x (Fin.cons z (fun i => e (v i))) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt (by norm_num)
  change fderiv ℝ (fun y => iteratedFDeriv ℝ k f y (fun i => e (v i))) x z = _
  simpa only [Fin.tail_cons, Fin.cons_zero] using
    (hd.iteratedFDeriv_succ_apply_left' (m := Fin.cons z (fun i => e (v i)))).symm

/-- The next actual jet energy is the sum of the actual gradient norms of
all current-order components, with no duplicated or omitted indices. -/
theorem coordinateJetEnergy_succ (e : OrthonormalBasis ι ℝ E) (k : ℕ)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ (k + 1) f x) :
    coordinateJetEnergy e (k + 1) f x =
      ∑ v : Fin k → ι, ‖fderiv ℝ (coordinateJetComponent e k f v) x‖ ^ 2 := by
  simp_rw [e.norm_dual, fderiv_coordinateJetComponent_apply e k hf]
  rw [Finset.sum_comm]
  rw [← Fintype.sum_prod_type (fun p : ι × (Fin k → ι) =>
    iteratedFDeriv ℝ (k + 1) f x (Fin.cons (e p.1) (fun i => e (p.2 i))) ^ 2)]
  unfold coordinateJetEnergy coordinateJetComponent
  symm
  apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => ι))
  intro v
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.consEquiv]

/-- Every actual jet energy has the Bernstein gradient bound by itself and
the next actual jet energy. This remains valid when either energy is zero. -/
theorem norm_fderiv_coordinateJetEnergy_sq_le (e : OrthonormalBasis ι ℝ E) (k : ℕ)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ (k + 1) f x) :
    ‖fderiv ℝ (coordinateJetEnergy e k f) x‖ ^ 2 ≤
      4 * coordinateJetEnergy e k f x * coordinateJetEnergy e (k + 1) f x := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x :=
    (hf.iteratedFDeriv_right (m := 1) (by norm_cast; omega)).differentiableAt (by norm_num)
  have hc (v : Fin k → ι) : DifferentiableAt ℝ (coordinateJetComponent e k f v) x :=
    hd.continuousMultilinear_apply_const (fun i => e (v i))
  rw [coordinateJetEnergy_succ e k hf]
  exact norm_fderiv_finite_square_energy_sq_le e (coordinateJetComponent e k f) hc

/-- Actual spatial jet energies are smooth on the same parameter slab and
open spatial domain; no extension across a time endpoint is introduced. -/
theorem contDiffOn_coordinateJetEnergy
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : Set P} {U : Set E} (hU : IsOpen U) (e : OrthonormalBasis ι ℝ E) (k : ℕ)
    {u : P → E → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (J ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : P × E => coordinateJetEnergy e k (u p.1) p.2) (J ×ˢ U) := by
  have hd := DifferentialGeometry.Analysis.spatial_iteratedFDeriv_contDiffOn hU hu k
  apply ContDiffOn.sum
  intro v hv
  let L : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ (E [×k]→L[ℝ] ℝ)).flipMultilinear (fun i => e (v i))
  exact (L.contDiff.comp_contDiffOn hd).pow 2

end RicciFlow.Analysis.Calculus
