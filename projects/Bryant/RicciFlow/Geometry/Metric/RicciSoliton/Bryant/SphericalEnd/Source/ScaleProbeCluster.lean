/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Bases

/-! # Connectedness of the possible values of a scalar blow-down observation

BCDMZ Proposition 3.2 uses the intermediate value theorem in the metric-flow
space at retained time `-1`. Real-valued observations admit a simpler variant.
Countably many possible limits already suffice; no lower bound on their
mutual distances is required. We use reciprocal scale tending to infinity.
-/
open Set Filter Metric
open scoped Topology
namespace BryantBlueprint.SphericalEnd

private theorem cluster_of_frequently_eq {f : ℝ → ℝ} {a : ℝ}
    (h : ∃ᶠ x in atTop, f x = a) : MapClusterPt a atTop f :=
  mapClusterPt_iff_frequently.mpr fun _ hs => h.mono fun _ he => he ▸ mem_of_mem_nhds hs

private theorem cluster_distances_contain_interval {f : ℝ → ℝ} {a ε : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (ha : MapClusterPt a atTop f)
    (hbad : ∃ᶠ x in atTop, ε ≤ dist (f x) a) :
    Ioo 0 ε ⊆ (fun y : ℝ => dist y a) '' {y | MapClusterPt y atTop f} := by
  intro c hc'
  let d := fun x => dist (f x) a
  have hhit : ∃ᶠ x in atTop, d x = c := by
    apply frequently_atTop.mpr
    intro R
    let T := max R 1
    have small := mapClusterPt_iff_frequently.mp ha (ball a c) (ball_mem_nhds _ hc'.1)
    obtain ⟨l, hlT, hl⟩ := frequently_atTop.mp small T
    obtain ⟨u, huT, hu⟩ := frequently_atTop.mp hbad T
    have hdom : Ici T ⊆ Ioi (0 : ℝ) := fun _ hx =>
      (show (0 : ℝ) < 1 by norm_num).trans_le ((le_max_right R 1).trans hx)
    have hcont : ContinuousOn d (Ici T) := fun x hx =>
      ((hf.mono hdom x hx).tendsto.dist tendsto_const_nhds)
    have hmem : c ∈ Icc (d l) (d u) := ⟨(mem_ball.mp hl).le, hc'.2.le.trans hu⟩
    obtain ⟨x, hx, hxc⟩ := isPreconnected_Ici.intermediate_value hlT huT hcont hmem
    exact ⟨x, (le_max_left ..).trans hx, hxc⟩
  have hs : ∃ᶠ x in atTop, f x = a + c ∨ f x = a - c := hhit.mono fun x hx => by
    change |f x - a| = c at hx
    rcases le_total a (f x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hx
      exact Or.inl (by linarith)
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hx
      exact Or.inr (by linarith)
  rcases frequently_or_distrib.mp hs with h | h
  · exact ⟨a + c, cluster_of_frequently_eq h, by simp [Real.dist_eq, abs_of_pos hc'.1]⟩
  · exact ⟨a - c, cluster_of_frequently_eq h, by simp [Real.dist_eq, abs_of_pos hc'.1]⟩

/-- A continuous real observation on a connected scale parameter with only
countably many cluster values converges to each of its cluster values. This
also allows a priori unbounded observations. -/
theorem tendsto_scale_probe_of_countable_clusters {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (ha : MapClusterPt a atTop f)
    (hc : Set.Countable {y | MapClusterPt y atTop f}) : Tendsto f atTop (𝓝 a) := by
  by_contra h
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨ε, hε, hbad⟩ := h
  let C := (fun y : ℝ => dist y a) '' {y | MapClusterPt y atTop f}
  have hC : Set.Countable C := hc.image _
  have hsub : Ioo 0 ε ⊆ C := cluster_distances_contain_interval hf ha hbad
  exact hε.not_ge (Cardinal.Real.Ioo_countable_iff.mp (hC.mono hsub))

/-- A realized isolated model value forces convergence of the entire
scale probe, even if all the other possible model values form a continuum. -/
theorem tendsto_scale_probe_of_isolated_cluster {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (ha : MapClusterPt a atTop f)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hiso : ∀ y, MapClusterPt y atTop f → dist y a < ρ → y = a) :
    Tendsto f atTop (𝓝 a) := by
  by_contra h
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨ε, hε, hbad⟩ := h
  let c := min ρ ε / 2
  have hc : 0 < c := half_pos (lt_min hρ hε)
  have he : c < ε := (half_lt_self (lt_min hρ hε)).trans_le (min_le_right ..)
  have hr : c < ρ := (half_lt_self (lt_min hρ hε)).trans_le (min_le_left ..)
  obtain ⟨y, hy, hdist⟩ := cluster_distances_contain_interval hf ha hbad ⟨hc, he⟩
  have hya := hiso y hy (hdist.trans_lt hr)
  change dist y a = c at hdist
  rw [hya, dist_self] at hdist
  exact hc.ne' hdist.symm

/-- Sequential compactness can be used directly as the geometric input:
every scale sequence has a subsequence whose limiting observable belongs
to one countable collection, and one particular sequence realizes `a`. -/
theorem tendsto_scale_probe_of_subsequential_models {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ioi 0)) {D : Set ℝ} (hD : D.Countable)
    (hm : ∀ r : ℕ → ℝ, Tendsto r atTop atTop → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ y ∈ D, Tendsto (f ∘ r ∘ σ) atTop (𝓝 y))
    (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) (ha : Tendsto (f ∘ r) atTop (𝓝 a)) :
    Tendsto f atTop (𝓝 a) := by
  apply tendsto_scale_probe_of_countable_clusters hf
      (ha.mapClusterPt.of_comp hr) (hD.mono ?_)
  intro y hy
  obtain ⟨u, hyu, hu⟩ := MapClusterPt.exists_seq_tendsto hy
  obtain ⟨σ, hσ, z, hz, hlim⟩ := hm u hu
  have he := tendsto_nhds_unique (hyu.comp hσ.tendsto_atTop) hlim
  rwa [he]

end BryantBlueprint.SphericalEnd
