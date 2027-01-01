/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-! # Dense approximation on varying source spaces -/
universe u v w
open Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Metric
/-- For nonexpanding maps on varying isometrically embedded sources, Cauchy
approximations on a dense set force Cauchy behavior along every point approximation. -/
theorem cauchySeq_of_dense_varying_approximations
    {Z Y : Type*} [MetricSpace Z] [PseudoEMetricSpace Y]
    {X : ℕ → Type*} [∀ n, MetricSpace (X n)]
    (e : ∀ n, X n → Z) (he : ∀ n, Isometry (e n))
    (f : ∀ n, X n → Y) (hf : ∀ n, LipschitzWith 1 (f n))
    {D : Set Z}
    (hD : ∀ d ∈ D, ∃ yn : ∀ n, X n,
      Tendsto (fun n => e n (yn n)) atTop (𝓝 d) ∧ CauchySeq (fun n => f n (yn n)))
    {x : Z} (hxD : x ∈ closure D) (xn : ∀ n, X n)
    (hx : Tendsto (fun n => e n (xn n)) atTop (𝓝 x)) :
    CauchySeq (fun n => f n (xn n)) := by
  apply EMetric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨a, ha, haε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  obtain ⟨d, hd, hxd⟩ := Metric.mem_closure_iff.mp hxD ((a : ℝ) / 8) (by positivity)
  obtain ⟨yn, hy, hcy⟩ := hD d hd
  have hnear : ∀ᶠ n in atTop, dist (e n (xn n)) (e n (yn n)) < (a : ℝ) / 4 :=
    (hx.dist hy).eventually (gt_mem_nhds (by linarith : dist x d < (a : ℝ) / 4))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  obtain ⟨M, hM⟩ := EMetric.cauchySeq_iff.mp hcy (ENNReal.ofReal ((a : ℝ) / 4))
    (ENNReal.ofReal_pos.mpr (by positivity))
  refine ⟨max N M, ?_⟩
  intro i hi j hj
  have houter (n : ℕ) (hn : N ≤ n) : edist (f n (xn n)) (f n (yn n)) <
      ENNReal.ofReal ((a : ℝ) / 4) := by
    have hb := hf n (xn n) (yn n)
    simp only [ENNReal.coe_one, one_mul] at hb
    rw [← (he n).edist_eq, edist_dist] at hb
    exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr (hN n hn))
  have hiN := (le_max_left N M).trans hi
  have hjN := (le_max_left N M).trans hj
  have hiM := (le_max_right N M).trans hi
  have hjM := (le_max_right N M).trans hj
  calc
    edist (f i (xn i)) (f j (xn j)) ≤
        edist (f i (xn i)) (f i (yn i)) +
          (edist (f i (yn i)) (f j (yn j)) + edist (f j (yn j)) (f j (xn j))) :=
      (edist_triangle _ _ _).trans (add_le_add le_rfl (edist_triangle _ _ _))
    _ ≤ ENNReal.ofReal ((a : ℝ) / 4) +
        (ENNReal.ofReal ((a : ℝ) / 4) + ENNReal.ofReal ((a : ℝ) / 4)) := by
      rw [edist_comm (f j (yn j)) (f j (xn j))]
      exact add_le_add (houter i hiN).le (add_le_add (hM i hiM j hjM).le (houter j hjN).le)
    _ ≤ (a : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ (a : ℝ) / 4) (by positivity),
        ← ENNReal.ofReal_add (by positivity : 0 ≤ (a : ℝ) / 4) (by positivity),
        ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      linarith
    _ < ε := haε
end Metric
