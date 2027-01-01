/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu upper distance argument.
-/
import Mathlib

/-! # Translating one straight segment before the weak limit

Use probability measure on both the parameter interval and the
translations. The cost of the two joins is bounded by A. Only the
spatially averaged squared speed is required to converge.
-/

open Filter Function MeasureTheory
open scoped Topology

namespace MMPCheck

/-- Average all competitors first. The one constant tested against speed
in the elementary square inequality is its mean on the entire product. -/
theorem upper_mean_energy
    {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {σ : Measure S} {ν : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    {d A B : ℝ} {v : S → E → ℝ} (hb : 0 ≤ B)
    (paths : ∀ᵐ w ∂ν, d ≤ A + ∫ s, v s w ∂σ)
    (iv : Integrable (uncurry v) (σ.prod ν))
    (iv₂ : Integrable (fun p : S × E => v p.1 p.2 ^ 2) (σ.prod ν))
    (energy : (∫ s, ∫ w, v s w ^ 2 ∂ν ∂σ) ≤ B ^ 2) :
    d ≤ A + B := by
  let m := ∫ p, (uncurry v) p ∂σ.prod ν
  have first : d ≤ A + m := by
    have h := integral_mono_ae (integrable_const d)
      ((integrable_const A).add iv.integral_prod_right) paths
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const A) iv.integral_prod_right] at h
    unfold m
    rw [integral_prod_symm _ iv]
    simpa only [integral_const, probReal_univ, one_smul] using h
  have tangent : (∫ p, 2 * m * (uncurry v) p - m ^ 2 ∂σ.prod ν) ≤
      ∫ p : S × E, v p.1 p.2 ^ 2 ∂σ.prod ν := by
    apply integral_mono ((iv.const_mul _).sub (integrable_const _)) iv₂
    intro p
    change 2 * m * v p.1 p.2 - m ^ 2 ≤ v p.1 p.2 ^ 2
    linarith [sq_nonneg (v p.1 p.2 - m)]
  rw [integral_sub (iv.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul, integral_prod _ iv₂] at tangent
  have h : m ^ 2 ≤ B ^ 2 := by
    change 2 * m * m - m ^ 2 ≤ ∫ s, ∫ w, v s w ^ 2 ∂ν ∂σ at tangent
    linarith
  have : m ≤ B := by nlinarith
  linarith

/-- First take the time limit at fixed translation radius. The limit
energy e is the pairing of the terminal metric with the translated
smooth density. A uniform bound on compact patches permits integration
over the segment parameter. -/
theorem upper_translated_segment
    {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {σ : Measure S} {ν : Measure E} [IsProbabilityMeasure σ] [IsProbabilityMeasure ν]
    {d : ℝ → ℝ} {A B : ℝ} {v : ℝ → S → E → ℝ} {e : S → ℝ}
    (hb : 0 ≤ B) (ie : Integrable e σ) (he : ∀ᵐ s ∂σ, e s ≤ B ^ 2)
    (paths : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ w ∂ν, d t ≤ A + ∫ s, v t s w ∂σ)
    (int : ∀ᶠ t in 𝓝[>] (0 : ℝ), Integrable (uncurry (v t)) (σ.prod ν) ∧
      Integrable (fun p : S × E => v t p.1 p.2 ^ 2) (σ.prod ν))
    {L : ℝ} (cap : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᵐ s ∂σ, ‖∫ w, v t s w ^ 2 ∂ν‖ ≤ L)
    (weak : ∀ᵐ s ∂σ, Tendsto (fun t => ∫ w, v t s w ^ 2 ∂ν) (𝓝[>] 0) (𝓝 (e s))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), d t ≤ A + (B + ε) := by
  intro ε hε
  have small : (∫ s, e s ∂σ) ≤ B ^ 2 := by
    simpa only [integral_const, probReal_univ, one_smul] using
      integral_mono_ae ie (integrable_const (B ^ 2)) he
  have lim : Tendsto (fun t => ∫ s, ∫ w, v t s w ^ 2 ∂ν ∂σ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ s, e s ∂σ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => L)
      (int.mono fun _ h => h.2.integral_prod_left.aestronglyMeasurable)
      cap (integrable_const _) weak
  have strict : (∫ s, e s ∂σ) < (B + ε) ^ 2 := by nlinarith
  filter_upwards [paths, int, lim.eventually (gt_mem_nhds strict)] with t cmp hv h
  exact upper_mean_energy (by positivity) cmp hv.1 hv.2 h.le

end MMPCheck
