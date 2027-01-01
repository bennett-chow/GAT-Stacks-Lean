/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSquareRate
import OriginalDiscCutoffEnergySources

/-! # Coercivity in operator norm for differentiated systems -/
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

/-- Coercivity uses the upper metric order and the inverse
target equivalence. No coordinate norms depend on the clock. -/
def nativeDiscCoerciveRateContract : Prop :=
  ∀ {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X) (z : X)
    (B : F ≃L[ℝ] G) (w : ℝ → X → F) (t : ℝ) (p : F),
    let Q := fun r x => ‖B (w r x)‖ ^ 2
    let D := fderiv ℝ (w t)
    let J := ∑ i, ‖B (D z (e i))‖ ^ 2
    let P := p - ∑ i, fderiv ℝ D z (e i) (e i)
    ContDiffAt ℝ ∞ (w t) z → HasDerivAt (fun r => w r z) p t →
    ∀ (g : X →L[ℝ] X →L[ℝ] ℝ) (R : ℝ), 1 ≤ R →
      (∀ u, g u u ≤ R * ‖u‖ ^ 2) → Matrix.of (fun i j => g (e i) (e j)) = 1 →
      ContDiffAt ℝ ∞ (Q t) z ∧
      (∑ i, (fderiv ℝ (Q t) z (e i)) ^ 2) ≤ 4 * Q t z * J ∧
      ‖D z‖ ≤ ‖(B.symm : G →L[ℝ] F)‖ * R * Real.sqrt J ∧
      ∃ d, HasDerivAt (fun r => Q r z) d t ∧
        d + nativeMetricTrace e z (Q t) ≤
          2 * ‖B (w t z)‖ * (‖(B : F →L[ℝ] G)‖ * ‖P‖) - 2 * J

open private normalized_square from RicciFlow.Geometry.Flow.RicciFlow.NativeCoerciveTrace

/-- Expand a unit input in the pointwise frame. The sum of the
coefficient squares is exactly its physical squared length. -/
theorem native_disc_coercive_rate : nativeDiscCoerciveRateContract := by
  intro X F G _ _ _ _ _ _ e z B w t p Q D J P hs hp g R hR hu he
  obtain ⟨hq, hg, d, hd, hr⟩ := native_disc_square_rate e z B w t p hs hp
  refine ⟨hq, hg, ?_, d, hd, ?_⟩
  · have hR' := zero_lt_one.trans_le hR
    have hj : 0 ≤ J := Finset.sum_nonneg fun _ _ => sq_nonneg _
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have h₁ : g v v ≤ R ^ 2 := by
      have h := hu v
      rw [hv, one_pow, mul_one] at h
      exact h.trans (by nlinarith)
    have h₂ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |g (e i) v|)
      (fun i => ‖B (D z (e i))‖)
    simp only [sq_abs, normalized_square g e he v] at h₂
    have h₃ : ‖B (D z v)‖ ≤ ∑ i, |g (e i) v| * ‖B (D z (e i))‖ := by
      have hex := congrArg (fun u => B (D z u)) (native_frame_resolve g e he v)
      simp only [_root_.map_sum, _root_.map_smul] at hex
      rw [← hex]
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_sum_le Finset.univ (fun i => g (e i) v • B (D z (e i)))
    have h₄ : ‖B (D z v)‖ ≤ R * Real.sqrt J := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt hj]
      exact (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans
        (h₂.trans (mul_le_mul_of_nonneg_right h₁ hj))
    rw [mul_assoc]
    have h₅ := (B.symm : G →L[ℝ] F).le_opNorm_of_le h₄
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] using h₅
  · rw [hr]
    have hb := (B : F →L[ℝ] G).le_opNorm P
    have h := (real_inner_le_norm (B (w t z)) (B P)).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    unfold J P at *
    linarith only [h]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_coercive_rate))

end DifferentialGeometry.PDE.RicciFlow
end
