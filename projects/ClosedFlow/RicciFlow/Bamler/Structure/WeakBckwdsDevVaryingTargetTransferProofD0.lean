/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetTransferProofD

/-! # Child (D0) of the varying-target transfer, proved: operator jets of `Hⱼ - δ`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7292. The statement is `WeakBckwdsDevVaryingTargetOperatorJetStatement`
(`WeakBckwdsDevVaryingTargetTransferProofD.lean`).

Every bilinear form on `ℝⁿ` is `T = Σₐ_b T(eₐ, e_b) eₐ* ⊗ e_b*` (`vttBilin_expand`), so
`Hⱼ - δ` is a finite sum of its coefficients times constant forms and its jets are bounded by
those of the coefficients. This proves (D), hence (T) over (J) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- The elementary bilinear form `(x, y) ↦ xₐ y_b`. -/
def vttElem {n : ℕ} (p : Fin n × Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (EuclideanSpace.proj p.1).smulRight (EuclideanSpace.proj p.2 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)

theorem vttElem_apply {n : ℕ} (p : Fin n × Fin n) (x y : EuclideanSpace ℝ (Fin n)) :
    vttElem p x y = x p.1 * y p.2 := by
  simp [vttElem]

theorem vtt_expand_vec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x = ∑ a, x a • EuclideanSpace.single a (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr x]
  simp [EuclideanSpace.basisFun_apply]

/-- **Expansion of a bilinear form in coordinates.** -/
theorem vttBilin_expand {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :
    T = ∑ p : Fin n × Fin n,
      T (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) • vttElem p := by
  ext x y
  rw [_root_.sum_apply, _root_.sum_apply]
  conv_lhs => rw [vtt_expand_vec x, vtt_expand_vec y]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    vttElem_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem vttDelta_single {n : ℕ} (a b : Fin n) :
    vttDelta n (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) =
      if a = b then 1 else 0 := by
  rw [vttDelta_apply, EuclideanSpace.inner_single_left]
  by_cases h : a = b
  · subst h
    simp
  · simp [h]

/-- **Child (D0), proved.** -/
theorem weakBckwdsDevVaryingTargetOperatorJet :
    WeakBckwdsDevVaryingTargetOperatorJetStatement := by
  intro n H ρ hH hHδ m ε hε
  set M : ℝ := ∑ p : Fin n × Fin n, ‖vttElem p‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun p _ => norm_nonneg _
  have hε' : 0 < ε / (M + 1) := div_pos hε (by linarith)
  filter_upwards [hH, hHδ m _ hε'] with j hj hjc y hy
  have hy1 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (ρ + 1) := by
    have h0 := mem_closedBall_zero_iff.1 hy
    exact mem_ball_zero_iff.2 (by linarith)
  have hy1' : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (ρ + 1) :=
    Metric.ball_subset_closedBall hy1
  have hHy : ContDiffAt ℝ ∞ (H j) y := hj.contDiffAt (Metric.isOpen_ball.mem_nhds hy1)
  let c : Fin n × Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun p z =>
    H j z (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1) -
      if p.1 = p.2 then 1 else 0
  let L : Fin n × Fin n → ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun p =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (vttElem p)
  have hc : ∀ p, ContDiffAt ℝ m (c p) y := fun p =>
    (((hHy.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
      contDiffAt_const).of_le (WbdHigherDeriv.nat_le_infty m)
  have hfun : (fun z => H j z - vttDelta n) = fun z => ∑ p, (L p ∘ c p) z := by
    funext z
    rw [vttBilin_expand (H j z - vttDelta n)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [L, c, vttDelta_single]
  rw [hfun]
  have hsum := iteratedFDerivWithin_fun_sum_apply (𝕜 := ℝ) (s := univ) uniqueDiffOn_univ
    (mem_univ y) (u := Finset.univ) (f := fun p => L p ∘ c p) (i := m)
    (fun p _ => ((L p).contDiff.contDiffAt.comp y (hc p)).contDiffWithinAt)
  simp only [iteratedFDerivWithin_univ] at hsum
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p : Fin n × Fin n,
      ‖iteratedFDeriv ℝ m (L p ∘ c p) y‖ ≤ ‖vttElem p‖ * (ε / (M + 1)) := by
    intro p
    refine ((L p).norm_iteratedFDeriv_comp_left (hc p) le_rfl).trans ?_
    have hL : ‖L p‖ ≤ ‖vttElem p‖ := by
      simp only [L, ContinuousLinearMap.norm_smulRight_apply]
      calc ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖vttElem p‖ ≤ 1 * ‖vttElem p‖ := by
            gcongr
            exact ContinuousLinearMap.norm_id_le
        _ = ‖vttElem p‖ := one_mul _
    exact mul_le_mul hL (hjc y hy1' p.1 p.2) (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [← Finset.sum_mul, ← hM]
  calc M * (ε / (M + 1)) ≤ (M + 1) * (ε / (M + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- **Child (D), proved.** -/
theorem weakBckwdsDevVaryingTargetDifference :
    WeakBckwdsDevVaryingTargetDifferenceStatement :=
  weakBckwdsDevVaryingTargetDifference_of_operatorJet weakBckwdsDevVaryingTargetOperatorJet

/-- **Child (T) over (J).** -/
theorem weakBckwdsDevVaryingTargetTransfer_of_jetBound
    (hJ : WeakBckwdsDevVaryingTargetJetBoundStatement) :
    WeakBckwdsDevVaryingTargetTransferStatement :=
  weakBckwdsDevVaryingTargetTransfer_of_children hJ weakBckwdsDevVaryingTargetDifference

end RicciFlow.Bamler.Structure
