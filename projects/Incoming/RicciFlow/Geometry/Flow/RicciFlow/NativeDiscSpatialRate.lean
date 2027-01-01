/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSystemAbsorption

/-! # Differentiating the principal part in fixed coordinates -/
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

open FCapacityCanonicalApproximation

/-- The derivative of each principal direction is evaluated
on the first derivative of the state. All third derivatives
are written as second derivatives of the enlarged state. -/
def nativeDiscSpatialRateContract : Prop :=
  ∀ {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} (b : Fin m → X)
    (A : Fin m → F → X) (f : F × (X →L[ℝ] F) → F) (w : X → F) (z : X),
    let D := fderiv ℝ w
    let H := fderiv ℝ D
    ContDiffAt ℝ ∞ w z → (∀ i, DifferentiableAt ℝ (A i) (w z)) →
    DifferentiableAt ℝ f (w z, D z) →
    HasFDerivAt (fun y => (∑ i, H y (b i) (A i (w y))) + f (w y, D y))
      ((∑ i, fderiv ℝ H z (b i) (A i (w z))) +
        (fderiv ℝ f (w z, D z)).comp ((D z).prod (H z)) +
        ∑ i, (H z (b i)).comp ((fderiv ℝ (A i) (w z)).comp (D z))) z

section Swap

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem third_cycle (w : X → F) (z : X) (h : ContDiffAt ℝ ∞ w z) (v a b : X) :
    let H := fderiv ℝ (fderiv ℝ w)
    fderiv ℝ H z v a b = fderiv ℝ H z a b v := by
  intro H
  have hd := h.fderiv_right (m := ∞) (by simp)
  have dh : DifferentiableAt ℝ H z :=
    (hd.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have he : (fun p => H p v b) =ᶠ[𝓝 z] (fun p => H p b v) := by
    filter_upwards [(h.of_le (m := 2) (by simp)).eventually (by simp)] with p hp
    exact hp.isSymmSndFDerivAt (by simp) v b
  have hv (c d : X) : fderiv ℝ (fun p => H p c d) z a = fderiv ℝ H z a c d := by
    have h₁ := dh.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) c z)
    have h₂ := h₁.clm_apply (hasFDerivAt_const (𝕜 := ℝ) d z)
    rw [h₂.fderiv]
    simp
  rw [← hv b v, ← he.fderiv_eq, hv v b]
  exact congrArg (fun L => L b) (hd.isSymmSndFDerivAt (by simp) v a)

private theorem moving_direction (w : X → F) (z a : X) (A : F → X)
    (h : ContDiffAt ℝ ∞ w z) (ha : DifferentiableAt ℝ A (w z)) :
    let D := fderiv ℝ w
    let H := fderiv ℝ D
    HasFDerivAt (fun y => H y a (A (w y)))
      (fderiv ℝ H z a (A (w z)) + (H z a).comp ((fderiv ℝ A (w z)).comp (D z))) z := by
  intro D H
  have hd := h.fderiv_right (m := ∞) (by simp)
  have dh : DifferentiableAt ℝ H z :=
    (hd.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have h₁ := dh.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) a z)
  have h₂ := ha.hasFDerivAt.comp z (h.differentiableAt (by simp)).hasFDerivAt
  refine (h₁.clm_apply h₂).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  have he : fderiv ℝ H z v a (A (w z)) = fderiv ℝ H z a (A (w z)) v :=
    third_cycle w z h v a (A (w z))
  simp [he, D, add_comm]

end Swap

/-- Differentiate the trace using fixed directions in the first
slot. The variation in the second slot is retained in full. -/
theorem native_disc_spatial_rate : nativeDiscSpatialRateContract := by
  intro X F _ _ _ _ m b A f w z D H h ha hf
  have h₁ : HasFDerivAt w (D z) z := (h.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasFDerivAt D (H z) z :=
    (h.fderiv_right (m := 1) (by simp)).differentiableAt_one.hasFDerivAt
  have h₃ := hf.hasFDerivAt.comp z (h₁.prodMk h₂)
  have h₄ := HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => moving_direction w z (b i) (A i) h (ha i))
  refine (h₄.add h₃).congr_fderiv ?_
  rw [Finset.sum_add_distrib, add_right_comm]

end DifferentialGeometry.PDE.RicciFlow
end
