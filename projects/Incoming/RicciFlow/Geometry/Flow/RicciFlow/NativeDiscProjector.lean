/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenTransport

/-! # Projective coordinates independent of a chosen lift -/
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

open scoped ComplexConjugate

/-- The normalized rank-one matrix of a nonzero complex column. -/
def nativeDiscProjector {β : Type*} [Fintype β] (z : β → ℂ) : β → β → ℂ :=
  fun i j => z i * conj (z j) / (∑ k, ‖z k‖ ^ 2 : ℝ)

/-- The matrix is smooth, invariant under changes of scale, and
recovers each normalized affine chart by division in one column. -/
def nativeDiscProjectorContract : Prop :=
  ∀ {β : Type*} [Fintype β] (z : β → ℂ) (b : β), z b ≠ 0 →
    ContDiffAt ℝ ∞ nativeDiscProjector z ∧
    (∀ a : ℂ, a ≠ 0 → nativeDiscProjector (a • z) = nativeDiscProjector z) ∧
    (∀ j, nativeDiscProjector z j j ≠ 0 ↔ z j ≠ 0) ∧
    ∀ j, nativeDiscProjector z j b / nativeDiscProjector z b b = z j / z b

/-- Normalize by the squared size of the entire lift, then use only
a nonvanishing component to read out ratios. -/
theorem native_disc_projector : nativeDiscProjectorContract := by
  intro β _ z b hb
  have hsum : 0 < ∑ k, ‖z k‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨b, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hb) 2⟩
  have hn : ((∑ k, ‖z k‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsum.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he (i : β) : ContDiffAt ℝ ∞ (fun w : β → ℂ => w i) z :=
      contDiffAt_pi.mp contDiffAt_id i
    have hd : ContDiffAt ℝ ∞ (fun w : β → ℂ => ∑ k, ‖w k‖ ^ 2) z :=
      ContDiffAt.sum fun k _ => (he k).norm_sq ℂ
    refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
    simp only [nativeDiscProjector, div_eq_mul_inv]
    exact ((he i).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (he j))).mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hd).inv hn)
  · intro a ha
    have hne : a * conj a ≠ 0 := mul_ne_zero ha (by simpa using ha)
    funext i j
    simp only [nativeDiscProjector, Pi.smul_apply, smul_eq_mul, map_mul, norm_mul,
      mul_pow, ← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    rw [mul_mul_mul_comm a _ (conj a), mul_div_mul_left _ _ hne]
  · intro j
    unfold nativeDiscProjector
    rw [div_ne_zero_iff, and_iff_left hn, Complex.mul_conj']
    simp
  intro j
  have hc : conj (z b) ≠ 0 := by simpa using hb
  unfold nativeDiscProjector
  rw [div_div_div_cancel_right₀ hn, mul_div_mul_right _ _ hc]

end DifferentialGeometry.PDE.RicciFlow
end
