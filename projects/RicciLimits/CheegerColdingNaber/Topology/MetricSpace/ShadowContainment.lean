/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.CompactShadow

/-! Properness upgrades pointwise closed-shadow stability to uniform
containment in every open neighborhood of the actual target shadow. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

namespace Metric

/-- Approximate shadows with vanishing distance-addition defects
are eventually contained in every open neighborhood of the closed target shadow. -/
theorem eventually_radialShadow_subset_of_defect_tendsto
    {X : Type*} [MetricSpace X] [ProperSpace X]
    {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hK : Tendsto K atTop (𝓝 L))
    {p : ℕ → X} {p₀ : X} (hp : Tendsto p atTop (𝓝 p₀))
    {a b ε : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hε : Tendsto ε atTop (𝓝 0))
    {B : ℕ → Set X}
    (hB : ∀ n, ∀ x ∈ B n, a n ≤ dist (p n) x ∧ dist (p n) x ≤ b n ∧
      ∃ z ∈ K n, |dist (p n) x + dist x z - dist (p n) z| ≤ ε n)
    {U : Set X} (hU : IsOpen U)
    (hsub : {x : X | a₀ ≤ dist p₀ x ∧ dist p₀ x ≤ b₀ ∧
      ∃ z ∈ L, dist p₀ x + dist x z = dist p₀ z} ⊆ U) :
    ∀ᶠ n in atTop, B n ⊆ U := by
  classical
  by_contra hn
  have hbad : ∃ᶠ n in atTop, ¬ B n ⊆ U := by simpa only [not_eventually] using hn
  have hpnear : ∀ᶠ n in atTop, dist (p n) p₀ < 1 :=
    (tendsto_iff_dist_tendsto_zero.mp hp).eventually (Iio_mem_nhds (by norm_num))
  have hbnear : ∀ᶠ n in atTop, b n < b₀ + 1 :=
    hb.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨φ,hφ,hφbad⟩ := extraction_of_frequently_atTop
    (hbad.and_eventually (hpnear.and hbnear))
  have hchoose : ∀ n, ∃ x ∈ B (φ n), x ∉ U := by
    intro n
    simpa only [not_subset] using (hφbad n).1
  choose x hxB hxU using hchoose
  have hxball : ∀ n, x n ∈ closedBall p₀ (b₀ + 2) := by
    intro n
    have hh := (hB (φ n) (x n) (hxB n)).2.1
    have hd := dist_triangle (x n) (p (φ n)) p₀
    rw [dist_comm (x n) (p (φ n))] at hd
    change dist (x n) p₀ ≤ b₀ + 2
    linarith [(hφbad n).2.1, (hφbad n).2.2]
  obtain ⟨x₀,hx₀,ψ,hψ,hxlim⟩ := (isCompact_closedBall p₀ (b₀ + 2)).tendsto_subseq hxball
  have hφψ := hφ.comp hψ
  have hshadow := mem_closed_radialShadow_of_defect_tendsto
    (hK.comp hφψ.tendsto_atTop) (hp.comp hφψ.tendsto_atTop) hxlim
    (ha.comp hφψ.tendsto_atTop) (hb.comp hφψ.tendsto_atTop) (hε.comp hφψ.tendsto_atTop)
    (fun n => hB (φ (ψ n)) (x (ψ n)) (hxB (ψ n)))
  have hev : ∀ᶠ n in atTop, x (ψ n) ∈ U := hxlim.eventually (hU.mem_nhds (hsub hshadow))
  obtain ⟨n,hn⟩ := hev.exists
  exact hxU (ψ n) hn

end Metric
