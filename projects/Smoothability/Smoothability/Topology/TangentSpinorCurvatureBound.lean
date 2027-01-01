/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentSpinorCurvatureEndomorphism
public import Smoothability.LinearAlgebra.SpinorHermitianBound
public import Smoothability.Topology.TangentSpinorHermitianRegularity

/-! # A compact intrinsic bound for the actual spin curvature endomorphism -/
public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff Topology
namespace Smoothability.TangentSpinLift
open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (s : TangentSpinLift I M)
local instance curvatureBoundNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
local instance curvatureBoundSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
local instance curvatureBoundBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
local instance curvatureBoundVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
local instance curvatureBoundSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle
local instance curvatureBoundMem (a : M) : MemTrivializationAtlas (s.spinorConnectionChart a) := by
  unfold spinorConnectionChart
  infer_instance

private theorem local_curvature_bound (a : M) :
    ∃ U : Set M, U ∈ nhds a ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ U, ∀ z : s.spinorCore.Fiber x,
        |(s.spinorHermitianFiber x z (s.spinCurvatureEndomorphism x z)).re| ≤
          C * (s.spinorHermitianFiber x z z).re := by
  let e := s.spinorConnectionChart a
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  let K : M → S →L[ℝ] S := fun x => (eh ⟨x, s.spinCurvatureEndomorphism x⟩).2
  let U := s.smoothFrameLiftCover.cover a
  have hK : ContMDiffOn I 𝓘(ℝ, S →L[ℝ] S) ∞ K U :=
    (eh.contMDiffOn_section_iff U.isOpen (by intro x hx; exact ⟨hx, hx⟩)).mp
      s.contMDiff_spinCurvatureEndomorphism.contMDiffOn
  have hKa : ContinuousAt K a := hK.continuousOn.continuousAt
    (U.isOpen.mem_nhds (s.smoothFrameLiftCover.mem_cover a))
  have hlt : ∀ᶠ x in nhds a, ‖K x‖ < ‖K a‖ + 1 :=
    hKa.norm.eventually_lt continuousAt_const (by linarith)
  refine ⟨{x | x ∈ U ∧ ‖K x‖ < ‖K a‖ + 1},
    Filter.inter_mem (U.isOpen.mem_nhds (s.smoothFrameLiftCover.mem_cover a)) hlt,
    4 * (‖K a‖ + 1), by positivity, ?_⟩
  intro x hx z
  let q := e.continuousLinearMapAt ℝ x
  have hKq : K x (q z) = q (s.spinCurvatureEndomorphism x z) := by
    change e.continuousLinearMapAt ℝ x
      (s.spinCurvatureEndomorphism x (e.symmL ℝ x (q z))) = _
    rw [e.symmL_continuousLinearMapAt hx.1]
  have hH (u v : s.spinorCore.Fiber x) :
      spinorHermitian (q u) (q v) = s.spinorHermitianFiber x u v := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx.1,
      Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e hx.1]
    exact s.spinorHermitianFiber_connectionChart a x hx.1 u v
  calc
    |(s.spinorHermitianFiber x z (s.spinCurvatureEndomorphism x z)).re| =
        |(spinorHermitian (q z) (K x (q z))).re| := by rw [hKq, hH]
    _ ≤ 4 * ‖K x‖ * (spinorHermitian (q z) (q z)).re :=
      abs_re_spinorHermitian_endomorphism_le (K x) (q z)
    _ ≤ 4 * (‖K a‖ + 1) * (spinorHermitian (q z) (q z)).re :=
      mul_le_mul_of_nonneg_right (by linarith [hx.2])
        ((sq_nonneg ‖q z‖).trans (norm_sq_le_spinorHermitian_self (q z)))
    _ = _ := by rw [hH]

/-- One nonnegative constant bounds the actual curvature pairing at EVERY
point and EVERY original spinor value. The chart norms enter only the proof. -/
theorem exists_spinCurvatureEndomorphism_bound [CompactSpace M] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, ∀ z : s.spinorCore.Fiber x,
      |(s.spinorHermitianFiber x z (s.spinCurvatureEndomorphism x z)).re| ≤
        C * (s.spinorHermitianFiber x z z).re := by
  classical
  choose U hU C hC hbound using s.local_curvature_bound
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hU x)
  refine ⟨∑ a ∈ t, C a, Finset.sum_nonneg (fun a _ => hC a), ?_⟩
  intro x z
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact (hbound a x hxa z).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun b _ => hC b) ha) (by
      change 0 ≤ (spinorHermitian (id (α := S) z) z).re
      exact (sq_nonneg ‖(id (α := S) z)‖).trans (norm_sq_le_spinorHermitian_self z)))

end Smoothability.TangentSpinLift
