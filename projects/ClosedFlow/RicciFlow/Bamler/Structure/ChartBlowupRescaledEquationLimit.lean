/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledJetLaplacian

/-! # The coordinate Laplacian near the Euclidean metric

Pure algebra for the approximate heat equation of Bamler III, arXiv:2009.03243v2, proof of
`Thm_NN_in_limit` (c), step A1: if the metric parts of coordinate jets converge to the Euclidean
ones, `G_n → 1` and `∂G_n → 0`, and the function parts stay bounded, then
`Δ_{G_n} Y_n - ∑_a ∂_a ∂_a Y_n → 0` (`tendsto_jetLaplacian_sub_trace`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology

namespace RicciFlow.Bamler.Structure

/-- A sequence tending to `0` times an eventually bounded sequence tends to `0`. -/
theorem tendsto_zero_mul_of_bdd {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {C : ℝ}
    (hg : ∀ᶠ n in atTop, |g n| ≤ C) : Tendsto (fun n => f n * g n) atTop (𝓝 0) :=
  hf.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
    (hg.mono fun n hn => by simpa [Real.norm_eq_abs] using hn))

variable {d : ℕ}

/-- **The coordinate Laplacian near the Euclidean metric.** -/
theorem tendsto_jetLaplacian_sub_trace {D : ℕ → CoordJet d}
    (h1 : Tendsto (fun n => (D n).1) atTop (𝓝 1))
    (h2 : ∀ l a b, Tendsto (fun n => (D n).2.1 l a b) atTop (𝓝 0)) {C : ℝ}
    (hY1 : ∀ᶠ n in atTop, ∀ a, |(D n).2.2.1 a| ≤ C)
    (hY2 : ∀ᶠ n in atTop, ∀ a b, |(D n).2.2.2 a b| ≤ C) :
    Tendsto (fun n => jetLaplacian (D n) - ∑ a, (D n).2.2.2 a a) atTop (𝓝 0) := by
  have hc : ContinuousAt Inv.inv (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (by simp)
  have hinv : Tendsto (fun n => (D n).1⁻¹) atTop (𝓝 1) := by
    have h := hc.tendsto.comp h1
    rwa [inv_one] at h
  have hent : ∀ a b, Tendsto (fun n => (D n).1⁻¹ a b) atTop
      (𝓝 ((1 : Matrix (Fin d) (Fin d) ℝ) a b)) :=
    fun a b => tendsto_matrix_entry hinv a b
  have hΓ : ∀ k a b, Tendsto (fun n => jetChristoffel (D n) k a b) atTop (𝓝 0) := by
    intro k a b
    unfold jetChristoffel
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun l _ =>
      (hent k l).mul ((((h2 a b l).add (h2 b a l)).sub (h2 l a b)).div_const 2)
    simpa using h
  have hrw : ∀ n, jetLaplacian (D n) - ∑ a, (D n).2.2.2 a a = ∑ a, ∑ b,
      (((D n).1⁻¹ a b - (1 : Matrix (Fin d) (Fin d) ℝ) a b) * (D n).2.2.2 a b -
        (D n).1⁻¹ a b * ∑ k, jetChristoffel (D n) k a b * (D n).2.2.1 k) := by
    intro n
    have htr : ∑ a, (D n).2.2.2 a a =
        ∑ a, ∑ b, (1 : Matrix (Fin d) (Fin d) ℝ) a b * (D n).2.2.2 a b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Matrix.one_apply]
    rw [htr, jetLaplacian, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold jetHess
    have hk : ∑ k, (D n).2.2.1 k * jetChristoffel (D n) k a b =
        ∑ k, jetChristoffel (D n) k a b * (D n).2.2.1 k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hk]
    ring
  refine (tendsto_congr hrw).mpr ?_
  have hA : ∀ a b, Tendsto (fun n => ((D n).1⁻¹ a b - (1 : Matrix (Fin d) (Fin d) ℝ) a b) *
      (D n).2.2.2 a b) atTop (𝓝 0) := by
    intro a b
    have h0 : Tendsto (fun n => (D n).1⁻¹ a b - (1 : Matrix (Fin d) (Fin d) ℝ) a b) atTop
        (𝓝 0) := by
      have h := (hent a b).sub_const ((1 : Matrix (Fin d) (Fin d) ℝ) a b)
      rwa [sub_self] at h
    exact tendsto_zero_mul_of_bdd h0 (hY2.mono fun n hn => hn a b)
  have hB : ∀ a b, Tendsto (fun n => (D n).1⁻¹ a b *
      ∑ k, jetChristoffel (D n) k a b * (D n).2.2.1 k) atTop (𝓝 0) := by
    intro a b
    have hs : Tendsto (fun n => ∑ k, jetChristoffel (D n) k a b * (D n).2.2.1 k) atTop
        (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun k _ =>
        tendsto_zero_mul_of_bdd (hΓ k a b) (hY1.mono fun n hn => hn k)
      simpa using h
    have h := (hent a b).mul hs
    rwa [mul_zero] at h
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun a _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun b _ => (hA a b).sub (hB a b)
  simpa using h

end RicciFlow.Bamler.Structure
