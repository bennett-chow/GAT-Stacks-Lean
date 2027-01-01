/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracCoordinates

/-! # Compact actual-chart upper bounds for the original Dirac operator -/
public section
noncomputable section
open Bundle TauCeti TauCeti.Manifold Set
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)
local instance boundAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
local instance boundSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
local instance boundBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance boundVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance boundSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

local instance boundMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

/-- A compact overlap supplies one coefficient bound BEFORE the section is chosen.
The derivative norm is the original model operator norm; no Hilbert H1 claim is made. -/
theorem exists_compact_chart_spinorDirac_bound (a b : M) (K : Set M) (hK : IsCompact K)
    (ha : K ⊆ (trivializationAt F (TangentSpace I) a).baseSet)
    (hb : K ⊆ s.smoothFrameLiftCover.cover b) (hInt : ∀ x ∈ K, I.IsInteriorPoint x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : ∀ y, s.spinorCore.Fiber y) (x : M), x ∈ K →
      MDifferentiableAt I (I.prod 𝓘(ℝ, S))
        (fun y => TotalSpace.mk' S y (ψ y)) x →
      ‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ x (s.spinorDirac ψ x)‖ ≤
        C * (‖(s.spinorConnectionChart b).continuousLinearMapAt ℝ x (ψ x)‖ +
          ‖fderiv ℝ ((fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)) ∘
            (extChartAt I a).symm) (extChartAt I a x)‖) := by
  let e := trivializationAt F (TangentSpace I) a
  let c := s.smoothFrameLiftCover
  let w := fun (i : Fin 4) x => e.continuousLinearMapAt ℝ x (c.frameColumn b i x)
  let G := fun (i : Fin 4) x => s.spinConnectionCoefficient b x (c.frameColumn b i x)
  let A : Fin 4 → S →L[ℝ] S := fun i =>
    (-Complex.I) • symbolRealContinuousLinearMap (Pi.single i 1)
  let B := fun x => ∑ i : Fin 4, ‖A i‖ * (‖w i x‖ + ‖G i x‖)
  let U := e.baseSet ∩ (c.cover b : Set M)
  have hU : IsOpen U := e.open_baseSet.inter (c.cover b).isOpen
  have hKU : K ⊆ U := fun x hx => ⟨ha hx, hb hx⟩
  have hw (i : Fin 4) : ContinuousOn (w i) K := by
    have hv := ((e.contMDiffOn_section_iff hU inter_subset_left).mp
      ((c.contMDiffOn_frameColumn b i).mono inter_subset_right))
    have hv' : ContMDiffOn I 𝓘(ℝ, F) ∞ (w i) U := by
      apply hv.congr
      intro x hx
      exact Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx.1 _
    exact hv'.continuousOn.mono hKU
  have hG (i : Fin 4) : ContinuousOn (G i) K :=
    (s.contMDiffOn_spinConnectionCoefficient_apply b subset_rfl (c.frameColumn b i)
      (c.contMDiffOn_frameColumn b i)).continuousOn.mono hb
  have hB : ContinuousOn B K := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.mul ((hw i).norm.add (hG i).norm)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hB
  refine ⟨max C 0, le_max_right _ _, fun ψ x hx hψ => ?_⟩
  let q := fun y => (s.spinorConnectionChart b).continuousLinearMapAt ℝ y (ψ y)
  let L := fderiv ℝ (q ∘ (extChartAt I a).symm) (extChartAt I a x)
  have hq := s.mdifferentiableAt_spinorConnectionChart b x (hb hx) ψ hψ
  have hd : (s.spinorConnectionChart b).continuousLinearMapAt ℝ x (s.spinorDirac ψ x) =
      ∑ i : Fin 4, A i (L (w i x) + G i x (q x)) := by
    rw [s.spinorDirac_in_original_coordinates b x (hb hx) ψ hψ]
    apply Finset.sum_congr rfl
    intro i _
    rw [mvfderiv_eq_fderiv_chart_apply a x (ha hx) (hInt x hx) q hq]
    dsimp only [G]
    rw [s.spinConnectionCoefficient_on b x (hb hx)]
    rfl
  have hBx : B x ≤ max C 0 := le_trans (hC ⟨x, hx, rfl⟩) (le_max_left _ _)
  change _ ≤ max C 0 * (‖q x‖ + ‖L‖)
  rw [hd]
  calc
    ‖∑ i : Fin 4, A i (L (w i x) + G i x (q x))‖ ≤
        ∑ i : Fin 4, ‖A i (L (w i x) + G i x (q x))‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, (‖A i‖ * (‖w i x‖ + ‖G i x‖)) * (‖q x‖ + ‖L‖) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ‖A i (L (w i x) + G i x (q x))‖ ≤
            ‖A i‖ * (‖L (w i x)‖ + ‖G i x (q x)‖) :=
          (A i).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
        _ ≤ ‖A i‖ * (‖L‖ * ‖w i x‖ + ‖G i x‖ * ‖q x‖) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (L.le_opNorm _) ((G i x).le_opNorm _)) (norm_nonneg _)
        _ ≤ (‖A i‖ * (‖w i x‖ + ‖G i x‖)) * (‖q x‖ + ‖L‖) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg (A i))
          nlinarith [mul_nonneg (norm_nonneg (w i x)) (norm_nonneg (q x)),
            mul_nonneg (norm_nonneg (G i x)) (norm_nonneg L)]
    _ = B x * (‖q x‖ + ‖L‖) := (Finset.sum_mul ..).symm
    _ ≤ max C 0 * (‖q x‖ + ‖L‖) :=
      mul_le_mul_of_nonneg_right hBx (add_nonneg (norm_nonneg _) (norm_nonneg _))

end Smoothability.TangentSpinLift
