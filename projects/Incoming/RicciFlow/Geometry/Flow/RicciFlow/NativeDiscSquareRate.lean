/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCutoffEnergy

/-! # Evolution of a squared norm in fixed target coordinates -/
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

/-- The spatial basis is held fixed at the point. The target
coordinates are fixed for the entire system. -/
def nativeDiscSquareRateContract : Prop :=
  ∀ {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X) (z : X)
    (B : F ≃L[ℝ] G) (w : ℝ → X → F) (t : ℝ) (p : F),
    let Q := fun r x => ‖B (w r x)‖ ^ 2
    let D := fderiv ℝ (w t)
    let J := ∑ i, ‖B (D z (e i))‖ ^ 2
    let P := p - ∑ i, fderiv ℝ D z (e i) (e i)
    ContDiffAt ℝ ∞ (w t) z → HasDerivAt (fun r => w r z) p t →
    ContDiffAt ℝ ∞ (Q t) z ∧
    (∑ i, (fderiv ℝ (Q t) z (e i)) ^ 2) ≤ 4 * Q t z * J ∧
    ∃ d, HasDerivAt (fun r => Q r z) d t ∧
      d + nativeMetricTrace e z (Q t) = 2 * ⟪B (w t z), B P⟫_ℝ - 2 * J

section Differential

variable {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private theorem square_first (B : F ≃L[ℝ] G) (f : X → F) (z v : X)
    (h : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun x => ‖B (f x)‖ ^ 2) z v = 2 * ⟪B (f z), B (fderiv ℝ f z v)⟫_ℝ := by
  have he := ((B : F →L[ℝ] G).hasFDerivAt.comp z h.hasFDerivAt).norm_sq.fderiv
  simpa [Function.comp_def, two_mul] using congrArg (fun l => l v) he

private theorem square_diagonal (B : F ≃L[ℝ] G) (f : X → F) (z v : X)
    (h : ContDiffAt ℝ ∞ f z) :
    fderiv ℝ (fderiv ℝ (fun x => ‖B (f x)‖ ^ 2)) z v v =
      2 * (⟪B (f z), B (fderiv ℝ (fderiv ℝ f) z v v)⟫_ℝ + ‖B (fderiv ℝ f z v)‖ ^ 2) := by
  let Q := fun x => ‖B (f x)‖ ^ 2
  have he : (fun x => fderiv ℝ Q x v) =ᶠ[𝓝 z]
      fun x => 2 * ⟪B (f x), B (fderiv ℝ f x v)⟫_ℝ := by
    filter_upwards [(h.of_le (m := 1) (by simp)).eventually (by simp)] with x hx
    exact square_first B f x v hx.differentiableAt_one
  have hQ : ContDiffAt ℝ ∞ Q z :=
    ((B : F →L[ℝ] G).contDiff.contDiffAt.comp z h).norm_sq ℝ
  have h₂ := (hQ.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have h₃ := (h.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hd := (h.differentiableAt (by simp)).hasFDerivAt
  have hv := hasFDerivAt_const (𝕜 := ℝ) v z
  have hb := (B : F →L[ℝ] G).hasFDerivAt.comp z hd
  have hc := (B : F →L[ℝ] G).hasFDerivAt.comp z (h₃.hasFDerivAt.clm_apply hv)
  have hu := (((hb.inner ℝ hc).const_mul (2 : ℝ))).fderiv
  have hx := congrArg (fun l => l v)
    ((h₂.hasFDerivAt.clm_apply hv).fderiv.symm.trans (he.fderiv_eq.trans hu))
  simpa [Q, fderivInnerCLM_apply, real_inner_self_eq_norm_sq] using hx

end Differential

/-- The square gives twice the same derivative energy with
negative sign, independently of the choice of target coordinates. -/
theorem native_disc_square_rate : nativeDiscSquareRateContract := by
  intro X F G _ _ _ _ _ _ e z B w t p Q D J P hs hp
  have hQ : ContDiffAt ℝ ∞ (Q t) z :=
    ((B : F →L[ℝ] G).contDiff.contDiffAt.comp z hs).norm_sq ℝ
  have ht := ((B : F →L[ℝ] G).hasFDerivAt.comp_hasDerivAt t hp).norm_sq
  refine ⟨hQ, ?_, _, ht, ?_⟩
  · unfold J
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold Q
    rw [square_first B (w t) z _ (hs.differentiableAt (by simp))]
    have h := abs_real_inner_le_norm (B (w t z)) (B (D z (e i)))
    have h' := sq_le_sq.mpr (h.trans (le_abs_self _))
    unfold D at *
    linarith only [h']
  · change 2 * ⟪B (w t z), B p⟫_ℝ + nativeMetricTrace e z (Q t) = _
    unfold nativeMetricTrace Q J P D
    simp only [square_diagonal B (w t) z _ hs, map_sub, _root_.map_sum, inner_sub_right,
      inner_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring

end DifferentialGeometry.PDE.RicciFlow
end
