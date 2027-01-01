/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Sequences

/-! Compactness criteria for moving points on shrinking or overlapping manifold patches. -/
open Set Filter Function
open scoped Topology
namespace Metric
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- An eventual assertion holds uniformly on a compact if it holds on every convergent
sequence of points after any increasing reindexing. -/
theorem eventually_forall_of_compact_moving {K : Set X} (hK : IsCompact K)
    {P : ℕ → X → Prop} (h : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (z : ℕ → X),
      (∀ i, z i ∈ K) → ∀ x ∈ K, Tendsto z atTop (𝓝 x) → ∀ᶠ i in atTop, P (σ i) (z i)) :
    ∀ᶠ i in atTop, ∀ x ∈ K, P i x := by
  by_contra! hn
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop hn
  choose z hz hb using hbad
  obtain ⟨x, hx, τ, hτ, ht⟩ := hK.tendsto_subseq hz
  obtain ⟨i, hi⟩ := (h (σ ∘ τ) (hσ.comp hτ) (z ∘ τ) (fun i => hz (τ i)) x hx ht).exists
  exact hb (τ i) hi

/-- Evaluation of uniform convergence at moving points. -/
theorem tendsto_uniform_moving {K : Set X} {f : ℕ → X → Y} {F : X → Y}
    (h : TendstoUniformlyOn f F atTop K) (hc : ContinuousOn F K)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) {z : ℕ → X} (hz : ∀ i, z i ∈ K)
    {x : X} (hx : x ∈ K) (ht : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun i => f (σ i) (z i)) atTop (𝓝 (F x)) := by
  have hF := (hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hz⟩)
  apply hF.congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hσ.eventually (Metric.tendstoUniformlyOn_iff.mp h ε hε)] with i hi
  simpa [Real.dist_eq, abs_of_nonneg dist_nonneg, dist_comm] using hi (z i) (hz i)

/-- Pointwise tests along convergent sequences determine uniform convergence to a
continuous limit on a compact metric parameter set. -/
theorem tendstoUniformlyOn_of_compact_moving {K : Set X} (hK : IsCompact K)
    {f : ℕ → X → Y} {F : X → Y} (hc : ContinuousOn F K)
    (h : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ (z : ℕ → X), (∀ i, z i ∈ K) →
      ∀ x ∈ K, Tendsto z atTop (𝓝 x) → Tendsto (fun i => f (σ i) (z i)) atTop (𝓝 (F x))) :
    TendstoUniformlyOn f F atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply eventually_forall_of_compact_moving hK
  intro σ hσ z hz x hx ht
  have hF := (hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hz⟩)
  have hd := hF.dist (h σ hσ z hz x hx ht)
  simpa only [dist_self, Function.comp_apply] using hd.eventually_lt_const (by simpa using hε)

end Metric
