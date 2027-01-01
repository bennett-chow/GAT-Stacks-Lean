/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Order.StrictMonoDiagonal
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Bases

/-! # A single locally isometric weak marking from the translated stage points -/
noncomputable section
open Set Filter Topology Metric TopologicalSpace
open scoped Topology
namespace BryantBlueprint.SteadyTranslation
variable {P Y Z : Type*} [MetricSpace P] [SeparableSpace P] [MetricSpace Y] [MetricSpace Z]

/-- A common subsequence realizes the entire product and preserves every
local distance given by the stage charts. Pointwise precompactness is sufficient;
the common correspondence need not itself be a proper metric space. -/
theorem exists_locally_isometric_weak_marking (e : Y → Z) (he : Isometry e) (G : ℕ → P → Z)
    (hsub : ∀ p : P, ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ∃ y : Y,
      Tendsto (fun n => G (σ (ρ n)) p) atTop (𝓝 (e y)))
    (hgeom : ∀ p : P, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball p r, ∀ y ∈ ball p r,
      Tendsto (fun n => dist (G n x) (G n y)) atTop (𝓝 (dist x y))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ f : P → Y,
      (∀ p, Tendsto (fun n => G (σ n) p) atTop (𝓝 (e (f p)))) ∧ Continuous f ∧
      ∀ p : P, ∃ r : ℝ, 0 < r ∧
        ∀ x ∈ ball p r, ∀ y ∈ ball p r, dist (f x) (f y) = dist x y := by
  classical
  rcases isEmpty_or_nonempty P with hP | hP
  · exact ⟨id, strictMono_id, isEmptyElim, fun p => isEmptyElim p, continuous_of_discreteTopology,
      fun p => isEmptyElim p⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq P
  obtain ⟨σ, hσ, htail⟩ := exists_strictMono_diagonal
    (P := fun k a => ∃ y : Y, Tendsto (fun n => G (a n) (u k)) atTop (𝓝 (e y)))
    (fun k a ha => hsub (u k) a ha)
    (fun _ _ _ ⟨y, hy⟩ b hb => ⟨y, hy.comp hb.tendsto_atTop⟩)
  have hdense (k : ℕ) : ∃ y : Y, Tendsto (fun n => G (σ n) (u k)) atTop (𝓝 (e y)) := by
    obtain ⟨y, hy⟩ := htail k
    exact ⟨y, (tendsto_add_atTop_iff_nat k).mp hy⟩
  have hall (p : P) : ∃ y : Y, Tendsto (fun n => G (σ n) p) atTop (𝓝 (e y)) := by
    obtain ⟨ρ, hρ, y, hy⟩ := hsub p σ hσ
    refine ⟨y, tendsto_nhds_of_cauchySeq_of_subseq ?_ hρ.tendsto_atTop hy⟩
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨r, hr, hdist⟩ := hgeom p
    have hsmall : 0 < min r (ε / 8) := lt_min hr (by positivity)
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hu p (min r (ε / 8)) hsmall
    have huk : u k ∈ ball p r := by
      rw [mem_ball, dist_comm]
      exact hk.trans_le (min_le_left _ _)
    have hpq := (hdist p (mem_ball_self hr) (u k) huk).comp hσ.tendsto_atTop
    have hε' : dist p (u k) < ε / 4 := lt_trans (hk.trans_le (min_le_right _ _)) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hpq.eventually_lt_const hε')
    obtain ⟨y₀, h₀⟩ := hdense k
    obtain ⟨L, hL⟩ := Metric.cauchySeq_iff.mp h₀.cauchySeq (ε / 4) (by positivity)
    refine ⟨max N L, fun i hi j hj => ?_⟩
    have h₁ := hN i (le_trans (le_max_left _ _) hi)
    have h₂ := hN j (le_trans (le_max_left _ _) hj)
    have h₃ := hL i (le_trans (le_max_right _ _) hi) j (le_trans (le_max_right _ _) hj)
    have ht := dist_triangle4 (G (σ i) p) (G (σ i) (u k)) (G (σ j) (u k)) (G (σ j) p)
    change dist (G (σ i) p) (G (σ i) (u k)) < _ at h₁
    change dist (G (σ j) p) (G (σ j) (u k)) < _ at h₂
    rw [dist_comm (G (σ j) (u k)) (G (σ j) p)] at ht
    linarith
  choose f hf using hall
  have hloc (p : P) : ∃ r : ℝ, 0 < r ∧
        ∀ x ∈ ball p r, ∀ y ∈ ball p r, dist (f x) (f y) = dist x y := by
    obtain ⟨r, hr, hdist⟩ := hgeom p
    refine ⟨r, hr, ?_⟩
    intro x hx y hy
    have h := tendsto_nhds_unique ((hf x).dist (hf y)) ((hdist x hx y hy).comp hσ.tendsto_atTop)
    exact (he.dist_eq _ _).symm.trans h
  refine ⟨σ, hσ, f, hf, ?_, hloc⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨r, hr, h⟩ := hloc p
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨min r ε, lt_min hr hε, fun q hq => ?_⟩
  rw [h q (hq.trans_le (min_le_left _ _)) p (mem_ball_self hr)]
  exact hq.trans_le (min_le_right _ _)

end BryantBlueprint.SteadyTranslation
