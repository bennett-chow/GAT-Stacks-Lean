/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.AxisProjection

/-! # Original joint almost-level projections for arbitrary-rank splitting maps -/

noncomputable section

open Metric Set
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.ScalarSplittingObservation

private theorem exists_pos_partial_projection (n k d : ℕ) (hn : 2 ≤ n) {R : ℝ} :
    ∀ {P ε : ℝ}, 0 < P → P < R → 0 < ε →
    ∃ θ > 0, θ ≤ 1 ∧ ∀ {δ : ℝ}, δ ≤ θ →
      ∀ (b : ScalarSplittingObservation.{u} n (2 * R) δ), b.rank = k →
      ∀ J : Finset (Fin b.rank), J.card ≤ d → ∃ π : closedBall b.center P → b.M,
        IsPartialProductProjection b.joint b.center J P ε π := by
  induction d with
  | zero =>
    intro P ε _ _ hε
    refine ⟨1,zero_lt_one,le_rfl,?_⟩
    intro δ _ b _ J hJ
    have h : J = ∅ := Finset.card_eq_zero.mp (by omega)
    subst J
    exact ⟨Subtype.val,isPartialProductProjection_empty _ _ _ hε.le⟩
  | succ d ih =>
    intro P ε hP hPR hε
    let Q := (P + R) / 2
    have hPQ : P < Q := by dsimp [Q]; linarith
    have hQR : Q < R := by dsimp [Q]; linarith
    let C := 4 + 8 * (4 * R)
    have hC : 0 < C := by dsimp [C]; linarith
    let η := min (Q - P) (ε / C)
    have hη : 0 < η := lt_min (sub_pos.mpr hPQ) (div_pos hε hC)
    obtain ⟨s,hs,hs1,hprev⟩ := ih hP hPR hη
    obtain ⟨t,ht,_,hnext⟩ := exists_pos_axis_projection.{u} n k hn (hP.trans hPQ) hQR hη
    refine ⟨min s t,lt_min hs ht,(min_le_left ..).trans hs1,?_⟩
    intro δ hδ b hk J hJ
    by_cases h : J.Nonempty
    · obtain ⟨j,hj⟩ := h
      let K := J.erase j
      have hK : K.card ≤ d := by
        dsimp [K]; rw [Finset.card_erase_of_mem hj]; omega
      obtain ⟨π,hπ⟩ := hprev (hδ.trans (min_le_left ..)) b hk K hK
      obtain ⟨σ,hσ⟩ := hnext (hδ.trans (min_le_right ..)) b hk j
      have hB (z : b.M) (hz : z ∈ closedBall b.center Q) : |b.joint z j| ≤ 4 * R := by
        have hz' : z ∈ ball b.center (2 * R) := (mem_closedBall.mp hz).trans_lt (by linarith)
        have h := b.abs_joint_coordinate_le (by omega) (hδ.trans ((min_le_left ..).trans hs1)) hz' j
        linarith
      have htol : C * η ≤ ε := by
        rw [mul_comm]; exact (le_div_iff₀ hC).mp (min_le_right ..)
      have hh := hπ.extend hσ (Finset.notMem_erase j J) hη.le
        (by linarith [show η ≤ Q - P from min_le_left ..]) (by linarith : 0 ≤ 4 * R) hB
        htol
      simpa only [K, Finset.insert_erase hj] using hh
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨Subtype.val,isPartialProductProjection_empty _ _ _ hε.le⟩

/-- On every strict interior ball, the complete tuple admits an approximate
Pythagorean projection into its original coordinatewise almost-zero level.
The tolerance is chosen before the manifold and the splitting observation. -/
theorem exists_pos_joint_almost_level_projection (n k : ℕ) (hn : 2 ≤ n) {P R ε : ℝ}
    (hP : 0 < P) (hPR : P < R) (hε : 0 < ε) :
    ∃ θ > 0, θ ≤ 1 ∧ ∀ {δ : ℝ}, δ ≤ θ →
      ∀ (b : ScalarSplittingObservation.{u} n (2 * R) δ), b.rank = k →
      ∃ π : closedBall b.center P → b.M,
        (∀ x, x.val = b.center → π x = b.center) ∧
        (∀ x, dist (π x) b.center ≤ dist x.val b.center + ε) ∧
        (∀ x j, |b.joint (π x) j| ≤ ε) ∧
        ∀ x y, |dist x.val y.val ^ 2 -
          (dist (π x) (π y) ^ 2 + ‖b.joint x.val - b.joint y.val‖ ^ 2)| ≤ ε := by
  obtain ⟨θ,hθ,hθ1,hprod⟩ := exists_pos_partial_projection.{u} n k k hn hP hPR hε
  refine ⟨θ,hθ,hθ1,?_⟩
  intro δ hδ b hk
  obtain ⟨π,hπ⟩ := hprod hδ b hk Finset.univ (by simp [hk])
  refine ⟨π,hπ.base,hπ.radius,?_,?_⟩
  · intro x j; simpa only [Finset.mem_univ,ite_true,sub_zero] using hπ.coordinate x j
  · intro x y
    rw [EuclideanSpace.real_norm_sq_eq]
    exact hπ.energy x y

end DifferentialGeometry.ScalarSplittingObservation
