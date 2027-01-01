/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.HausdorffWitness
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Closed metric shadows of compact endpoint sets are compact in proper
spaces. Vanishing triangle defects retain the actual endpoint witness under
Hausdorff convergence, providing a metric input for moving-shadow measure bounds. -/

noncomputable section
namespace Metric
open Set Filter TopologicalSpace
open scoped Topology

/-- A bounded closed radial shadow of a compact endpoint set is compact. -/
theorem isCompact_closed_radialShadow
    {X : Type*} [MetricSpace X] [ProperSpace X] (p : X) {K : Set X} (hK : IsCompact K)
    (a b : ℝ) :
    IsCompact {x : X | a ≤ dist p x ∧ dist p x ≤ b ∧
      ∃ z ∈ K, dist p x + dist x z = dist p z} := by
  let T : Set (X × X) := (closedBall p b ×ˢ K) ∩
    {w | a ≤ dist p w.1 ∧ dist p w.1 + dist w.1 w.2 = dist p w.2}
  have hT : IsCompact T := ((isCompact_closedBall p b).prod hK).inter_right
    ((isClosed_le continuous_const (continuous_const.dist continuous_fst)).inter
      (isClosed_eq ((continuous_const.dist continuous_fst).add
        (continuous_fst.dist continuous_snd)) (continuous_const.dist continuous_snd)))
  have heq : Prod.fst '' T = {x : X | a ≤ dist p x ∧ dist p x ≤ b ∧
      ∃ z ∈ K, dist p x + dist x z = dist p z} := by
    ext x
    constructor
    · rintro ⟨⟨y,z⟩, ⟨⟨hy,hz⟩, ha, he⟩, rfl⟩
      exact ⟨ha, by simpa only [mem_closedBall, dist_comm] using hy, z, hz, he⟩
    · rintro ⟨ha,hb,z,hz,he⟩
      refine ⟨(x,z), ⟨⟨?_,hz⟩,ha,he⟩,rfl⟩
      simpa only [mem_closedBall, dist_comm] using hb
  rw [← heq]
  exact hT.image continuous_fst

/-- Vanishing distance-addition defects and converging radius buffers
produce a genuine target shadow point, retaining a compact-limit endpoint. -/
theorem mem_closed_radialShadow_of_defect_tendsto
    {X : Type*} [MetricSpace X]
    {K : ℕ → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hK : Tendsto K atTop (𝓝 L))
    {p x : ℕ → X} {p₀ x₀ : X} (hp : Tendsto p atTop (𝓝 p₀)) (hx : Tendsto x atTop (𝓝 x₀))
    {a b ε : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hε : Tendsto ε atTop (𝓝 0))
    (hmem : ∀ n, a n ≤ dist (p n) (x n) ∧ dist (p n) (x n) ≤ b n ∧
      ∃ z ∈ K n, |dist (p n) (x n) + dist (x n) z - dist (p n) z| ≤ ε n) :
    a₀ ≤ dist p₀ x₀ ∧ dist p₀ x₀ ≤ b₀ ∧
      ∃ z ∈ L, dist p₀ x₀ + dist x₀ z = dist p₀ z := by
  choose z hz heq using fun n => (hmem n).2.2
  obtain ⟨z₀,hz₀,φ,hφ,hzlim⟩ := NonemptyCompacts.exists_subseq_tendsto_of_mem hK z hz
  have hp' := hp.comp hφ.tendsto_atTop
  have hx' := hx.comp hφ.tendsto_atTop
  refine ⟨le_of_tendsto_of_tendsto' ha (hp.dist hx) (fun n => (hmem n).1),
    le_of_tendsto_of_tendsto' (hp.dist hx) hb (fun n => (hmem n).2.1), z₀,hz₀,?_⟩
  have hzero : Tendsto (fun n => |dist (p (φ n)) (x (φ n)) +
      dist (x (φ n)) (z (φ n)) - dist (p (φ n)) (z (φ n))|) atTop (𝓝 0) :=
    squeeze_zero (fun _ => abs_nonneg _) (fun n => heq (φ n)) (hε.comp hφ.tendsto_atTop)
  have hlim := (((hp'.dist hx').add (hx'.dist hzlim)).sub (hp'.dist hzlim)).abs
  have hz := tendsto_nhds_unique hlim hzero
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)
end Metric
