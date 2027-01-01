/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! # Uniform compact-target bounds for varying nonexpanding maps -/
open Set Filter
open scoped ENNReal NNReal Topology
universe u v w q a
namespace LipschitzWith

/-- For nonexpanding maps on varying pseudometric source spaces, actual point-and-
value approximations imply one eventual bound for ALL source points and all
target points in a compact set. The ambient maps are isometries, the value space
may be extended pseudometric, and the index filter is arbitrary. -/
theorem eventually_edist_le_add_on_compact_of_varying_sources
    {ι : Type a} {l : Filter ι} {X : ι → Type u} [∀ n, PseudoMetricSpace (X n)]
    {Y : Type v} [PseudoMetricSpace Y] {Z : Type w} [PseudoMetricSpace Z]
    {W : Type q} [PseudoEMetricSpace W]
    (i : ∀ n, X n → Z) (hi : ∀ n, Isometry (i n)) (j : Y → Z) (hj : Isometry j)
    (f : ∀ n, X n → W) (hf : ∀ n, LipschitzWith 1 (f n))
    (g : Y → W) (hg : LipschitzWith 1 g)
    (ha : ∀ y, ∃ xn : ∀ n, X n,
      Tendsto (fun n => i n (xn n)) l (𝓝 (j y)) ∧
      Tendsto (fun n => f n (xn n)) l (𝓝 (g y)))
    {K : Set Y} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ x : X n, ∀ y ∈ K,
      edist (f n x) (g y) ≤ edist (i n x) (j y) + ENNReal.ofReal ε := by
  classical
  choose p hp hq using ha
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨U, _, hU, hcover⟩ := hK.finite_cover_balls hδ
  have hevent (z : Y) : ∀ᶠ n in l,
      edist (i n (p z n)) (j z) ≤ ENNReal.ofReal δ ∧
      edist (f n (p z n)) (g z) ≤ ENNReal.ofReal δ := by
    have hp0 : Tendsto (fun n => edist (i n (p z n)) (j z)) l (𝓝 0) := by
      simpa only [edist_self] using (hp z).edist (tendsto_const_nhds (x := j z))
    have hq0 : Tendsto (fun n => edist (f n (p z n)) (g z)) l (𝓝 0) := by
      simpa only [edist_self] using (hq z).edist (tendsto_const_nhds (x := g z))
    exact (hp0.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)).and
      (hq0.eventually_lt_const (ENNReal.ofReal_pos.mpr hδ)) |>.mono (fun _ h => ⟨h.1.le, h.2.le⟩)
  filter_upwards [hU.eventually_all.mpr (fun z _ => hevent z)] with n hn x y hy
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hcover hy)
  obtain ⟨hzU, hyz⟩ := mem_iUnion.mp hz
  have hyz' : edist y z ≤ ENNReal.ofReal δ := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (Metric.mem_ball.mp hyz).le
  have hzy : edist z y ≤ ENNReal.ofReal δ := (edist_comm z y).trans_le hyz'
  have hnear : edist (i n x) (i n (p z n)) ≤
      edist (i n x) (j y) + ENNReal.ofReal δ + ENNReal.ofReal δ := by
    calc
      _ ≤ edist (i n x) (j y) + edist (j y) (j z) + edist (j z) (i n (p z n)) :=
        edist_triangle4 _ _ _ _
      _ ≤ _ := add_le_add (add_le_add_right ((hj.edist_eq y z).trans_le hyz') _)
        ((edist_comm _ _).trans_le (hn z hzU).1)
  have hfg : edist (f n x) (f n (p z n)) ≤ edist (i n x) (i n (p z n)) := by
    simpa only [ENNReal.coe_one, one_mul, (hi n).edist_eq] using (hf n) x (p z n)
  have hgzy : edist (g z) (g y) ≤ ENNReal.ofReal δ :=
    (by simpa only [ENNReal.coe_one, one_mul] using hg z y :
      edist (g z) (g y) ≤ edist z y).trans hzy
  calc
    _ ≤ edist (f n x) (f n (p z n)) + edist (f n (p z n)) (g z) + edist (g z) (g y) :=
      edist_triangle4 _ _ _ _
    _ ≤ (edist (i n x) (j y) + ENNReal.ofReal δ + ENNReal.ofReal δ) +
        ENNReal.ofReal δ + ENNReal.ofReal δ :=
      add_le_add (add_le_add (hfg.trans hnear) (hn z hzU).2) hgzy
    _ = _ := by
      rw [add_assoc, add_assoc, add_assoc, ← ENNReal.ofReal_add hδ.le,
        ← ENNReal.ofReal_add hδ.le, ← ENNReal.ofReal_add hδ.le]
      · congr 2
        dsimp [δ]
        ring
      all_goals positivity
end LipschitzWith
