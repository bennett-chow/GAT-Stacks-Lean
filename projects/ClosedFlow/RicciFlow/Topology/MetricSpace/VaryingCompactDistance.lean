/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.MetricSpace.VaryingCompactBound
import Mathlib.Topology.MetricSpace.HausdorffDistance
/-! # Uniform control away from compact target sets -/
universe u v w q a
open Set Filter
open scoped ENNReal NNReal Topology
namespace LipschitzWith
/-- The compact-target approximation bound extends to every target point with
exact error twice its distance to the compact set. The empty compact set is allowed. -/
theorem eventually_edist_le_add_infEDist_of_varying_sources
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
    ∀ᶠ n in l, ∀ x : X n, ∀ y : Y,
      edist (f n x) (g y) ≤ edist (i n x) (j y) + 2 * Metric.infEDist y K +
        ENNReal.ofReal ε := by
  by_cases hne : K.Nonempty
  · filter_upwards [eventually_edist_le_add_on_compact_of_varying_sources
      i hi j hj f hf g hg ha hK hε] with n hn x y
    obtain ⟨z, hz, he⟩ := hK.exists_infEDist_eq_edist hne y
    have hgzy : edist (g z) (g y) ≤ edist y z := by
      simpa only [ENNReal.coe_one, one_mul, edist_comm z y] using hg z y
    calc
      edist (f n x) (g y) ≤ edist (f n x) (g z) + edist (g z) (g y) := edist_triangle _ _ _
      _ ≤ (edist (i n x) (j z) + ENNReal.ofReal ε) + edist y z :=
        add_le_add (hn x z hz) hgzy
      _ ≤ ((edist (i n x) (j y) + edist y z) + ENNReal.ofReal ε) + edist y z := by
        exact add_le_add (add_le_add
          ((edist_triangle _ _ _).trans_eq (congrArg (fun a => edist (i n x) (j y) + a)
            (hj.edist_eq y z))) le_rfl) le_rfl
      _ = edist (i n x) (j y) + 2 * Metric.infEDist y K + ENNReal.ofReal ε := by
        rw [he, two_mul]
        ac_rfl
  · have hE : K = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [hE]
end LipschitzWith
