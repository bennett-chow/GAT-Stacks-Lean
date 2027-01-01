/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.CompactShadow

/-! Shadow incidence survives the original maps of vanishing distortion.
All three source points lie in the actual map domain, and their images and
endpoint compact sets converge in the prescribed target metric space. -/

noncomputable section
namespace Metric
open Set Filter TopologicalSpace
open scoped Topology

/-- Actual source shadow points pass through a common family of
vanishing-distortion maps to the genuine closed target shadow. -/
theorem mem_closed_radialShadow_of_distortion
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)] {Y : Type*} [MetricSpace Y]
    (f : ∀ n, X n → Y) (p x : ∀ n, X n) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ n, ∀ u v : X n, |dist (f n u) (f n v) - dist u v| ≤ δ n)
    {K : ℕ → NonemptyCompacts Y} {L : NonemptyCompacts Y} (hK : Tendsto K atTop (𝓝 L))
    {p₀ x₀ : Y} (hp : Tendsto (fun n => f n (p n)) atTop (𝓝 p₀))
    (hx : Tendsto (fun n => f n (x n)) atTop (𝓝 x₀))
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀))
    (hsource : ∀ n, a n ≤ dist (p n) (x n) ∧ dist (p n) (x n) ≤ b n ∧
      ∃ z : X n, f n z ∈ K n ∧ dist (p n) (x n) + dist (x n) z = dist (p n) z) :
    a₀ ≤ dist p₀ x₀ ∧ dist p₀ x₀ ≤ b₀ ∧
      ∃ z ∈ L, dist p₀ x₀ + dist x₀ z = dist p₀ z := by
  choose z hz heq using fun n => (hsource n).2.2
  have ha' : Tendsto (fun n => a n - δ n) atTop (𝓝 a₀) := by
    simpa only [sub_zero] using ha.sub hδ
  have hb' : Tendsto (fun n => b n + δ n) atTop (𝓝 b₀) := by
    simpa only [add_zero] using hb.add hδ
  have hε : Tendsto (fun n => 3 * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul 3
  apply mem_closed_radialShadow_of_defect_tendsto hK hp hx ha' hb' hε
  intro n
  have hpx := abs_le.mp (hdis n (p n) (x n))
  have hxz := abs_le.mp (hdis n (x n) (z n))
  have hpz := abs_le.mp (hdis n (p n) (z n))
  have hs := hsource n
  have he := heq n
  refine ⟨by linarith [hs.1], by linarith [hs.2.1], f n (z n), hz n, ?_⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end Metric
