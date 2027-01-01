/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartBound
public import Smoothability.LinearAlgebra.SpinorEnergyComparison
public import Smoothability.Topology.TangentSpinorHermitianRegularity
public import Smoothability.Topology.TangentChiralDirac

/-! # Actual original Hermitian energy bounds for full and positive chiral Dirac -/
public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold Set
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance energyBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance energyVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance energyMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance
local instance energyChiral (r : ℂ) : FiberBundle E(r) (s.chiralSpinorCore r).Fiber :=
  s.chiralSpinorSmoothAtlas r

/-- The compact chart bound controls the SAME actual Hermitian output energy. -/
theorem exists_compact_chart_spinorDirac_energy_bound
    (a b : M) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : ∀ y, s.spinorCore.Fiber y) (x : M), x ∈ K →
      MDifferentiableAt I (I.prod 𝓘(ℝ, S))
        (fun y => TotalSpace.mk' S y (ψ y)) x →
      (s.spinorHermitianFiber x (s.spinorDirac ψ x) (s.spinorDirac ψ x)).re ≤
        C * (‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ x)‖ ^ 2 +
          ‖fderiv ℝ ((fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)) ∘
            (extChartAt I a).symm) (extChartAt I a x)‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := s.exists_compact_chart_spinorDirac_bound a b K hK ha hb hInt
  refine ⟨8 * C ^ 2, mul_nonneg (by norm_num) (sq_nonneg _), fun ψ x hx hψ => ?_⟩
  let d := (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (s.spinorDirac ψ x)
  let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
  let L := fderiv ℝ (q ∘ (extChartAt I a).symm) (extChartAt I a x)
  have hform : spinorHermitian d d =
      s.spinorHermitianFiber x (s.spinorDirac ψ x) (s.spinorDirac ψ x) := by
    dsimp only [d]
    rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ (hb hx)]
    exact s.spinorHermitianFiber_connectionChart b x (hb hx) _ _
  have hd : ‖d‖ ≤ C * (‖q x‖ + ‖L‖) := hbound ψ x hx hψ
  have hsq := (sq_le_sq₀ (norm_nonneg d)
    (mul_nonneg hC (add_nonneg (norm_nonneg (q x)) (norm_nonneg L)))).2 hd
  change _ ≤ (8 * C ^ 2) * (‖q x‖ ^ 2 + ‖L‖ ^ 2)
  rw [← hform]
  calc
    (spinorHermitian d d).re ≤ 4 * ‖d‖ ^ 2 := spinorHermitian_self_le_four_norm_sq d
    _ ≤ 4 * (C * (‖q x‖ + ‖L‖)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ ≤ (8 * C ^ 2) * (‖q x‖ ^ 2 + ‖L‖ ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (‖q x‖ - ‖L‖))]

/-- The genuine positive restriction has the same uniform local energy estimate,
using its actual full-spinor inclusions and the unchanged original Hermitian form. -/
theorem exists_compact_chart_positiveSpinorDirac_energy_bound
    (a b : M) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : ∀ y, (s.chiralSpinorCore 1).Fiber y) (x : M), x ∈ K →
      MDifferentiableAt I (I.prod 𝓘(ℝ, E(1)))
        (fun y => (⟨y, ψ y⟩ : (s.chiralSpinorCore 1).TotalSpace)) x →
      (s.spinorHermitianFiber x
        (s.chiralSpinorInclusion (-1) ⟨x, s.positiveSpinorDirac ψ x⟩).2
        (s.chiralSpinorInclusion (-1) ⟨x, s.positiveSpinorDirac ψ x⟩).2).re ≤
      C * (‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ x
          (s.chiralSpinorInclusion 1 ⟨x, ψ x⟩).2‖ ^ 2 +
        ‖fderiv ℝ ((fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y
          (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2) ∘
          (extChartAt I a).symm) (extChartAt I a x)‖ ^ 2) := by
  obtain ⟨C, hC, hbound⟩ := s.exists_compact_chart_spinorDirac_energy_bound a b K hK ha hb hInt
  refine ⟨C, hC, fun ψ x hx hψ => ?_⟩
  let φ : ∀ y, s.spinorCore.Fiber y := fun y => (s.chiralSpinorInclusion 1 ⟨y, ψ y⟩).2
  have hφ := (s.contMDiff_positiveSpinorInclusion.mdifferentiableAt (by simp)).comp x hψ
  have he := congrArg (fun z : s.spinorCore.TotalSpace => id (α := S) z.2)
    (s.positiveSpinorDirac_inclusion x ψ hψ)
  change (s.chiralSpinorInclusion (-1) ⟨x, s.positiveSpinorDirac ψ x⟩).2 =
    s.spinorDirac φ x at he
  rw [he]
  exact hbound φ x hx hφ

end Smoothability.TangentSpinLift
