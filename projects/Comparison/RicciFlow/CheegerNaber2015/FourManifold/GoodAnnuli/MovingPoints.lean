/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.Sequences
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Comparisons

/-! A prescribed sequence in a compact annulus has a pointed limit in that same annulus. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Metric
variable {X : ℕ → Type*} [∀ i, PseudoMetricSpace (X i)] {p q : ∀ i, X i}
  {Y : Type*} [MetricSpace Y] [ProperSpace Y] {b : Y}

/-- Recenter on the prescribed source sequence and retain both its radial bounds. -/
theorem TendstoPointedGromovHausdorff.exists_subseq_at_annular_points
    (h : TendstoPointedGromovHausdorff X p b) {r R : ℝ}
    (hD : ∀ i, r ≤ dist (q i) (p i) ∧ dist (q i) (p i) ≤ R) :
    ∃ (σ : ℕ → ℕ) (y : Y), StrictMono σ ∧ r ≤ dist y b ∧ dist y b ≤ R ∧
      TendstoPointedGromovHausdorff (fun i => X (σ i)) (fun i => q (σ i)) y := by
  obtain ⟨φ, hφ, ⟨C⟩⟩ := h.exists_expandingPointedComparisons
  let z i := C.map i (q (φ i))
  have hmem : ∀ᶠ i in atTop, q (φ i) ∈ ball (p (φ i)) (C.radius i) :=
    (C.radius_top.eventually_gt_atTop R).mono fun i hi => (hD (φ i)).2.trans_lt hi
  have hdist : ∀ᶠ i in atTop, |dist (z i) b - dist (q (φ i)) (p (φ i))| ≤ C.error i := by
    filter_upwards [hmem] with i hi
    simpa only [z, C.base] using
      C.distortion i _ hi _ (mem_ball_self (C.radius_pos i))
  have hclosed : ∀ᶠ i in atTop, z i ∈ closedBall b (R+1) := by
    filter_upwards [hdist, C.error_zero.eventually_lt_const zero_lt_one] with i hi he
    exact (show dist (z i) b ≤ R+1 by linarith [(abs_le.mp hi).2, (hD (φ i)).2])
  obtain ⟨y, _, ψ, hψ, hy⟩ := (isCompact_closedBall b (R+1)).tendsto_subseq' hclosed.frequently
  have hd := hy.dist (tendsto_const_nhds (x := b))
  have he := C.error_zero.comp hψ.tendsto_atTop
  have hpair := hψ.tendsto_atTop.eventually hdist
  refine ⟨φ ∘ ψ, y, hφ.comp hψ, ?_, ?_, ?_⟩
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hd.add he)
    filter_upwards [hpair] with i hi
    linarith [(abs_le.mp hi).1, (hD (φ (ψ i))).1]
  · apply le_of_tendsto_of_tendsto (by simpa using hd.sub he) tendsto_const_nhds
    filter_upwards [hpair] with i hi
    linarith [(abs_le.mp hi).2, (hD (φ (ψ i))).2]
  · intro T hT ε hε
    let a := ε / 4
    have ha : 0 < a := by dsimp [a]; positivity
    filter_upwards [hψ.tendsto_atTop.eventually hmem, he.eventually_lt_const ha,
      (Metric.tendsto_nhds.mp hy a ha),
      (C.radius_top.comp hψ.tendsto_atTop).eventually_gt_atTop (T + dist y b + 4*a)]
      with i hi herr hyi hR
    let j := ψ i
    change C.error j < a at herr
    let f (w : ball (p (φ j)) (C.radius j)) := C.map j w.val
    obtain ⟨_, F, h₀, hdis, hden⟩ := exists_pointed_approximation_recenter
      (p (φ j)) b y (C.radius j) T a (C.radius_pos j) hT ha hR f (C.base j)
      (fun x w => (C.distortion j _ x.property _ w.property).trans herr.le)
      (fun w hw => by
        obtain ⟨x, hx, hnear⟩ := C.dense j w (ball_subset_ball (by linarith) hw)
        exact ⟨⟨x, hx⟩, hnear.trans herr.le⟩) ⟨q (φ j), hi⟩ hyi.le
    rw [show 4*a = ε by dsimp [a]; ring] at hdis hden
    exact ⟨F, h₀, hdis, hden⟩

end Metric
