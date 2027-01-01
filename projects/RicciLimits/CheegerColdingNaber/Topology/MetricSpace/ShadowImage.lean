/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.ShadowContainment

/-! Uniform shadow containment through the original maps, retaining
their actual source radius bounds, endpoint images and distortion. -/

noncomputable section
open Set Metric Filter TopologicalSpace
open scoped Topology ENNReal

namespace Metric

/-- Images of actual source shadows eventually lie in every open
neighborhood of the target shadow under the original vanishing-distortion maps. -/
theorem eventually_image_radialShadow_subset
    (X : ℕ → Type*) [∀ n, PseudoMetricSpace (X n)]
    {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    (f : ∀ n, X n → Y) (p : ∀ n, X n) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (hdis : ∀ n, ∀ u v : X n, |dist (f n u) (f n v) - dist u v| ≤ δ n)
    {K : ℕ → NonemptyCompacts Y} {L : NonemptyCompacts Y} (hK : Tendsto K atTop (𝓝 L))
    {p₀ : Y} (hp : Tendsto (fun n => f n (p n)) atTop (𝓝 p₀))
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) {B : ∀ n, Set (X n)}
    (hsource : ∀ n, ∀ x ∈ B n, a n ≤ dist (p n) x ∧ dist (p n) x ≤ b n ∧
      ∃ z : X n, f n z ∈ K n ∧ dist (p n) x + dist x z = dist (p n) z)
    {U : Set Y} (hU : IsOpen U)
    (hsub : {x : Y | a₀ ≤ dist p₀ x ∧ dist p₀ x ≤ b₀ ∧
      ∃ z ∈ L, dist p₀ x + dist x z = dist p₀ z} ⊆ U) :
    ∀ᶠ n in atTop, f n '' B n ⊆ U := by
  have ha' : Tendsto (fun n => a n - δ n) atTop (𝓝 a₀) := by
    simpa only [sub_zero] using ha.sub hδ
  have hb' : Tendsto (fun n => b n + δ n) atTop (𝓝 b₀) := by
    simpa only [add_zero] using hb.add hδ
  have hε : Tendsto (fun n => 3 * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul 3
  apply eventually_radialShadow_subset_of_defect_tendsto hK hp ha' hb' hε _ hU hsub
  rintro n _ ⟨x,hx,rfl⟩
  obtain ⟨hax,hxb,z,hz,he⟩ := hsource n x hx
  have hpx := abs_le.mp (hdis n (p n) x)
  have hxz := abs_le.mp (hdis n x z)
  have hpz := abs_le.mp (hdis n (p n) z)
  refine ⟨by linarith, by linarith, f n z, hz, ?_⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Metric
