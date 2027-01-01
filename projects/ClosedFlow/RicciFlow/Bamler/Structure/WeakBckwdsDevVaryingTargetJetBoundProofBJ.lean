/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevVaryingTargetJetBoundProof

/-! # Child (BJ) of the jet bound, proved: operator jets of the pullback

The statement is `VtjPullbackJetStatement` (`WeakBckwdsDevVaryingTargetJetBoundProof.lean`).
By `vttBilin_expand` the pullback is `Σₐ_b fⱼ(z, eₐ, e_b) eₐ* ⊗ e_b*` with
`fⱼ(q) = Hⱼ(Aⱼ q₁)(DAⱼ q₂, DAⱼ q₃)`. The jets of `z ↦ fⱼ(z, eₐ, e_b)` are bounded by local Faà di
Bruno (`VttDiff.comp_bound`) through those of `fⱼ` at `(z, eₐ, e_b) ∈ K × B̄ × B̄`, which are
within `1` of those of `h` eventually, and the jets of `h` are bounded on the compact set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- **Child (BJ), proved.** -/
theorem vtjPullbackJet : VtjPullbackJetStatement := by
  intro n A H h K W ρ hK hW hKW hA hmap hH hHδ hh hpos hconv i
  have hinf := WbdHigherDeriv.nat_le_infty
  set S := K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) with hS
  have hSc : IsCompact S := hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hjb : ∀ l : ℕ, ∃ Λ : ℝ, ∀ q ∈ S, ‖iteratedFDeriv ℝ l h q‖ ≤ Λ := fun l =>
    hSc.exists_bound_of_continuousOn fun q hq =>
      ((hh q hq).iteratedFDeriv_right (m := 0) (i := l)
        (by rw [zero_add]; exact hinf l)).continuousAt.continuousWithinAt
  choose Λf hΛf using hjb
  set Λ : ℝ := ∑ l ∈ Finset.range (i + 1), |Λf l| with hΛdef
  have hΛ : ∀ l ≤ i, ∀ q ∈ S, ‖iteratedFDeriv ℝ l h q‖ ≤ Λ := fun l hl q hq =>
    (hΛf l q hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |Λf k|) (fun k _ => abs_nonneg (Λf k))
        (Finset.mem_range.2 (by omega))))
  set Mp : ℝ := ∑ p : Fin n × Fin n, ‖vttElem p‖ with hMp
  set Bd : ℝ := (i.factorial : ℝ) * (1 + Λ) * 1 ^ i with hBd
  refine ⟨Mp * Bd, ?_⟩
  obtain ⟨k0, hk0⟩ := hconv i 1 one_pos
  filter_upwards [eventually_ge_atTop k0, hA, hmap, hH] with j hj hAj hmj hHj z hz
  have hzW := hKW hz
  have hAz : ContDiffAt ℝ ∞ (A j) z := hAj.contDiffAt (hW.mem_nhds hzW)
  have hHz : ContDiffAt ℝ ∞ (H j) (A j z) := by
    refine hHj.contDiffAt (Metric.isOpen_ball.mem_nhds ?_)
    have h0 := mem_closedBall_zero_iff.1 (hmj hzW)
    exact mem_ball_zero_iff.2 (by linarith)
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q => H j (A j q.1) (fderiv ℝ (A j) q.1 q.2.1) (fderiv ℝ (A j) q.1 q.2.2)
  let c : Fin n × Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun p y =>
    f (y, EuclideanSpace.single p.1 1, EuclideanSpace.single p.2 1)
  let L : Fin n × Fin n → ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun p =>
    (ContinuousLinearMap.id ℝ ℝ).smulRight (vttElem p)
  -- each coefficient
  have hcoef : ∀ p : Fin n × Fin n,
      ContDiffAt ℝ i (c p) z ∧ ‖iteratedFDeriv ℝ i (c p) z‖ ≤ Bd := by
    intro p
    set e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p.1 1 with he1
    set e2 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single p.2 1 with he2
    have hq : (z, e1, e2) ∈ S :=
      ⟨hz, mem_closedBall_zero_iff.2 (by simp [e1]), mem_closedBall_zero_iff.2 (by simp [e2])⟩
    let g : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun y => ((0 : EuclideanSpace ℝ (Fin n)), (e1, e2)) +
        ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
          (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) y
    have hg : ∀ y, g y = (y, e1, e2) := fun y => by simp [g]
    have hcg : c p = f ∘ g := funext fun y => by
      simp only [Function.comp_apply, hg]
      rfl
    have hgc : ContDiff ℝ ∞ g := contDiff_const.add
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).contDiff
    have hfl : ∀ l : ℕ, ContDiffAt ℝ l f (g z) := fun l => by
      rw [hg]
      exact weakBckwdsDevVaryingTarget_pull_contDiffAt (q := (z, e1, e2)) hAz hHz l
    rw [hcg]
    refine ⟨(hfl i).comp z (hgc.contDiffAt.of_le (hinf i)), ?_⟩
    refine VttDiff.comp_bound (hfl i) (hgc.contDiffAt.of_le (hinf i)) (c := 1 + Λ) (D := 1)
      (fun l hl => ?_) (fun l hl1 _ => ?_)
    · rw [hg]
      have hfl' : ContDiffAt ℝ l f (z, e1, e2) := by rw [← hg]; exact hfl l
      have hhl : ContDiffAt ℝ l h (z, e1, e2) := (hh _ hq).of_le (hinf l)
      have h1 : ‖iteratedFDeriv ℝ l (fun y => f y - h y) (z, e1, e2)‖ ≤ 1 :=
        hk0 j hj l hl (z, e1, e2) hq
      have hsum : (fun y => f y - h y) + h = f := by
        funext y
        simp
      rw [← hsum, iteratedFDeriv_add_apply (hfl'.sub hhl) hhl]
      refine (norm_add_le _ _).trans ?_
      linarith [hΛ l hl _ hq]
    · refine (VtjJet.aff_bound _ _ z hl1).trans ?_
      rw [one_pow]
      exact ContinuousLinearMap.norm_inl_le_one _ _ _
  have hfun : VtjJet.pull (A j) (H j) = fun y => ∑ p, (L p ∘ c p) y := by
    funext y
    rw [vttBilin_expand (VtjJet.pull (A j) (H j) y)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [L, c, f, VtjJet.pull_apply]
  rw [hfun]
  have hsum := iteratedFDerivWithin_fun_sum_apply (𝕜 := ℝ) (s := univ) uniqueDiffOn_univ
    (mem_univ z) (u := Finset.univ) (f := fun p => L p ∘ c p) (i := i)
    (fun p _ => ((L p).contDiff.contDiffAt.comp z (hcoef p).1).contDiffWithinAt)
  simp only [iteratedFDerivWithin_univ] at hsum
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p : Fin n × Fin n,
      ‖iteratedFDeriv ℝ i (L p ∘ c p) z‖ ≤ ‖vttElem p‖ * Bd := by
    intro p
    refine ((L p).norm_iteratedFDeriv_comp_left (hcoef p).1 le_rfl).trans ?_
    have hL : ‖L p‖ ≤ ‖vttElem p‖ := by
      simp only [L, ContinuousLinearMap.norm_smulRight_apply]
      calc ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖vttElem p‖ ≤ 1 * ‖vttElem p‖ := by
            gcongr
            exact ContinuousLinearMap.norm_id_le
        _ = ‖vttElem p‖ := one_mul _
    exact mul_le_mul hL (hcoef p).2 (norm_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [← Finset.sum_mul]

end RicciFlow.Bamler.Structure
