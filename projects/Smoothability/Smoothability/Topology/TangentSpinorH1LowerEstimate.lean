/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorWeitzenbockEnergy
public import Smoothability.Topology.TangentSpinorH1Completion

/-! # The lower Dirac estimate on the original intrinsic H1 completion -/
public section
noncomputable section
open Bundle TauCeti MeasureTheory
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] (s : TangentSpinLift I M)
local instance h1LowerAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance h1LowerSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance h1LowerBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance h1LowerVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance h1LowerSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

private theorem scalar_lower_bound {n d j K : ℝ} (hn : 0 ≤ n) (hd : 0 ≤ d) (hj : 0 ≤ j)
    (hK : 0 ≤ K) (h : n ^ 2 ≤ d ^ 2 + (K + 1) * j ^ 2) :
    n ≤ (K + 1) * (d + j) := by
  have hK1 : 0 ≤ K + 1 := by linarith
  have hsq : n ^ 2 ≤ ((K + 1) * (d + j)) ^ 2 := by
    calc
      n ^ 2 ≤ d ^ 2 + (K + 1) * j ^ 2 := h
      _ ≤ (K + 1) * (d ^ 2 + j ^ 2) := by
        nlinarith [mul_nonneg hK (sq_nonneg d)]
      _ ≤ (K + 1) * (d + j) ^ 2 := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg hd hj]) hK1
      _ ≤ (K + 1) ^ 2 * (d + j) ^ 2 := mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg K]) (sq_nonneg (d + j))
      _ = _ := by ring
  exact (sq_le_sq₀ hn (mul_nonneg hK1 (add_nonneg hd hj))).mp hsq

private theorem exists_native_lower_bound :
    ∃ C : NNReal, ∀ ψ : s.SmoothSpinorH1,
      ‖ψ‖ ≤ (C : ℝ) * (‖s.smoothSpinorH1Dirac ψ‖ + ‖s.smoothSpinorH1ToL2 ψ‖) := by
  obtain ⟨K, hK, hbound⟩ := s.exists_spinorGradient_energy_bound
  refine ⟨⟨K + 1, by linarith⟩, fun ψ => ?_⟩
  have hb := hbound (s.toH1SpinorSection ψ) (s.toH1SpinorSection ψ).contMDiff
  have hd := s.norm_spinorL2Embedding_sq (s.smoothSpinorH1Dirac ψ)
  have hj := s.norm_spinorL2Embedding_sq (s.smoothSpinorH1ToL2 ψ)
  rw [s.spinorL2Embedding.norm_map] at hd hj
  change ‖s.smoothSpinorH1Dirac ψ‖ ^ 2 =
    ∫ x, (s.spinorHermitianFiber x (s.spinorDirac (s.toH1SpinorSection ψ) x)
      (s.spinorDirac (s.toH1SpinorSection ψ) x)).re ∂s.metricVolume at hd
  change ‖s.smoothSpinorH1ToL2 ψ‖ ^ 2 =
    ∫ x, (s.spinorHermitianFiber x (s.toH1SpinorSection ψ x)
      (s.toH1SpinorSection ψ x)).re ∂s.metricVolume at hj
  rw [← hd, ← hj] at hb
  have hn := s.norm_smoothSpinorH1_sq ψ
  apply scalar_lower_bound (norm_nonneg ψ) (norm_nonneg (s.smoothSpinorH1Dirac ψ))
    (norm_nonneg (s.smoothSpinorH1ToL2 ψ)) hK
  nlinarith

/-- A uniform lower estimate on the SAME intrinsic H1 completion, with the
original bounded Dirac operator and faithful original map to L2. Compactness
of that map and maximal-adjoint domain regularity are separate obligations. -/
theorem exists_norm_spinorH1_le_dirac_add_L2 :
    ∃ C : NNReal, ∀ u : s.SpinorH1,
      ‖u‖ ≤ (C : ℝ) * (‖s.spinorH1Dirac u‖ + ‖s.spinorH1ToL2 u‖) := by
  obtain ⟨C, hC⟩ := s.exists_native_lower_bound
  refine ⟨C, fun u => ?_⟩
  refine s.denseRange_spinorH1Embedding.induction_on u
    (isClosed_le continuous_norm
      (continuous_const.mul (s.spinorH1Dirac.continuous.norm.add
        s.spinorH1ToL2.continuous.norm))) ?_
  intro ψ
  rw [s.spinorH1Dirac_embedding, s.spinorH1ToL2_embedding,
    s.spinorH1Embedding.norm_map, s.spinorL2Embedding.norm_map, s.spinorL2Embedding.norm_map]
  exact hC ψ

end Smoothability.TangentSpinLift
