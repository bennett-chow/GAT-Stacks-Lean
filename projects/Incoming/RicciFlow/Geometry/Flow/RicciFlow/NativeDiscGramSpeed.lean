/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPrimitiveRate

/-! # Smooth dependence of the physical volume speed on the metric -/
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

/-- Smoothness of the actual twice-log-volume expression as a
function of the continuous bilinear form in a fixed frame. -/
def nativeDiscGramSpeedContract : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X),
    ContDiffOn ℝ ∞ (fun G : X →L[ℝ] X →L[ℝ] ℝ =>
      2 * Real.log (Real.sqrt (Matrix.of (fun i j => G (b i) (b j))).det))
      {G | G.IsInvertible}

open scoped Matrix.Norms.Elementwise

private theorem gram_det_ne {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] (b : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X)
    (G : X →L[ℝ] X →L[ℝ] ℝ) (h : G.IsInvertible) :
    (Matrix.of (fun i j => G (b i) (b j))).det ≠ 0 := by
  have he : G.toBilinForm.toMatrix b = Matrix.of (fun i j => G (b i) (b j)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [← he, ← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_eq_bot]
  intro x y heq
  apply h.bijective.1
  ext z
  exact DFunLike.congr_fun heq z

/-- The determinant never vanishes on the invertible state set.
On its negative component the totalized real square root is locally
constant. On the physical component it is smooth and positive. -/
theorem native_disc_gram_speed : nativeDiscGramSpeedContract := by
  intro X _ _ _ b
  let D := fun G : X →L[ℝ] X →L[ℝ] ℝ => (Matrix.of (fun i j => G (b i) (b j))).det
  have hd : ContDiff ℝ ∞ D := by
    refine (Matrix.contDiff_det (𝕜 := ℝ) (n := ∞)).comp ?_
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
    exact (contDiff_id.clm_apply contDiff_const).clm_apply contDiff_const
  intro G hG
  apply ContDiffAt.contDiffWithinAt
  rcases lt_or_gt_of_ne (gram_det_ne b G hG) with hn | hp
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hd.continuous.continuousAt.eventually (gt_mem_nhds hn)] with H hh
    change 2 * Real.log (Real.sqrt (D H)) = 0
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hh), Real.log_zero, mul_zero]
  have hlog : ContDiffAt ℝ ∞ Real.log (Real.sqrt (D G)) :=
    Real.contDiffAt_log.mpr (Real.sqrt_pos.mpr hp).ne'
  have hl := hlog.comp G (hd.contDiffAt.sqrt hp.ne')
  exact (contDiffAt_const (c := (2 : ℝ))).mul hl

end DifferentialGeometry.PDE.RicciFlow
end
