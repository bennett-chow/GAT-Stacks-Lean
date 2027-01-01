/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceSplit

/-! # Holomorphic discs from residual equations -/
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

/-- A local holomorphic parametrization fixing the piece. Its remaining
equations vanish at the center and have a linear differential bound.
The map is not required to take values in the piece in advance. -/
def nativeDiscPieceResidual {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (S : Set N) (x : N) : Prop :=
  ∃ (g : N → N) (m : ℕ) (q : N → (Fin m → ℂ)) (C : ℝ),
    g x = x ∧ q x = 0 ∧ (∀ᶠ y in 𝓝[S] x, g y = y) ∧
    ∀ᶠ y in 𝓝 x, ContDiffAt ℂ 2 g y ∧ DifferentiableAt ℂ q y ∧
      ‖fderiv ℂ q y‖ ≤ C * ‖q y‖ ∧ (q y = 0 → g y ∈ S)

/-- Derive an actual local disc from the differential inequality.
The parameter radius two also works at isolated points. -/
def nativeDiscPieceDiscContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    (S U : Set N) (x : N), U ∈ 𝓝 x → nativeDiscPieceResidual S x →
    ∀ᶠ y in 𝓝[S] x, ∃ G : ℂ → N, G 0 = x ∧ G 1 = y ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 2, ContDiffAt ℂ 2 G z ∧ G z ∈ U ∧ G z ∈ S

private lemma residual_zero {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [FiniteDimensional ℂ N] {m : ℕ} (q : N → (Fin m → ℂ)) (x : N) (C : ℝ)
    (hx : q x = 0)
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ q y ∧ ‖fderiv ℂ q y‖ ≤ C * ‖q y‖) :
    ∀ᶠ y in 𝓝 x, q y = 0 := by
  have ht : ∀ᶠ y in 𝓝 x, |C| * ‖y - x‖ < 1 := by
    have hc : ContinuousAt (fun y => |C| * ‖y - x‖) x := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simp))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hd.and ht)
  have hd' (y) (hy : y ∈ Metric.closedBall x r) : DifferentiableAt ℂ q y :=
    (hball hy).1.1
  have hc : ContinuousOn q (Metric.closedBall x r) :=
    fun y hy => (hd' y hy).continuousAt.continuousWithinAt
  have hx' := Metric.mem_closedBall_self (x := x) hr.le
  let : ProperSpace N := FiniteDimensional.proper ℂ N
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall x r).exists_isMaxOn ⟨x, hx'⟩ hc.norm
  have hm (y) (hy : y ∈ Metric.closedBall x r) : ‖q y‖ ≤ ‖q p‖ := hmax hy
  have hb (y) (hy : y ∈ Metric.closedBall x r) : ‖fderiv ℂ q y‖ ≤ |C| * ‖q p‖ :=
    (hball hy).1.2.trans (mul_le_mul (le_abs_self C) (hm y hy) (norm_nonneg _) (abs_nonneg _))
  have hle := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hd' hb hx' hp
  rw [hx, sub_zero, mul_right_comm] at hle
  have hz : ‖q p‖ ≤ 0 := by
    by_contra! h
    exact (not_lt_of_ge hle) (mul_lt_of_lt_one_left h (hball hp).2)
  filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
  exact norm_le_zero_iff.mp ((hm y hy).trans hz)

/-- The whole small ball satisfies the residual equations. A short
affine line in the parameter ball therefore gives the desired disc. -/
theorem native_disc_piece_disc : nativeDiscPieceDiscContract := by
  intro N _ _ _ S U x hu h
  obtain ⟨g, m, q, C, hx, hq, he, hg⟩ := h
  have hz := residual_zero q x C hq (hg.mono fun _ h => ⟨h.2.1, h.2.2.1⟩)
  have ht := hg.self_of_nhds.1.continuousAt
  have hU : ∀ᶠ y in 𝓝 x, g y ∈ U := ht.preimage_mem_nhds (hx.symm ▸ hu)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hg.and (hz.and hU))
  filter_upwards [he, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos hr))]
    with y hy hy'
  let L := fun z : ℂ => x + z • (y - x)
  have hL : ContDiff ℂ 2 L := contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨g ∘ L, by simp [L, hx], by simp [L, hy], ?_⟩
  intro z h
  have hsmall : L z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, show L z - x = z • (y - x) by simp [L], norm_smul]
    rw [Metric.mem_ball, dist_zero_right] at h
    rw [Metric.mem_ball, dist_eq_norm] at hy'
    exact (mul_le_mul_of_nonneg_right h.le (norm_nonneg _)).trans_lt (by linarith)
  obtain ⟨⟨hs, _, _, hmem⟩, hzero, hu'⟩ := hball hsmall
  exact ⟨hs.comp z hL.contDiffAt, hu', hmem hzero⟩

end DifferentialGeometry.PDE.RicciFlow
end
