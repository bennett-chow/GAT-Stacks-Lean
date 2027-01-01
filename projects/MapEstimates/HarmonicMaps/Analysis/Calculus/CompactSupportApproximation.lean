/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Support
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Holder
import DifferentialGeometry.Analysis.Sobolev.Euclidean.LocallyLipschitz.CompactSupport
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Bounded smooth approximation with support control

A continuous compactly supported Euclidean function admits smooth approximants
with a common compact support inside any prescribed open neighborhood, a common
supremum bound, and pointwise convergence. These are genuine mollifications.
-/
open MeasureTheory Filter Set
open scoped ContDiff NNReal Topology
noncomputable section
open DifferentialGeometry.Analysis.Sobolev

/-- Support-preserving smooth approximation of a continuous compactly supported function.
The common bound allows integration against arbitrary finite measures, including singular ones. -/
theorem Continuous.exists_bounded_smooth_approx_of_hasCompactSupport
    {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hφU : tsupport φ ⊆ U) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin d))) (B : ℝ)
      (ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ),
      IsCompact K ∧ K ⊆ U ∧
      (∀ k, ContDiff ℝ ∞ (ψ k) ∧ tsupport (ψ k) ⊆ K ∧ ∀ x, ‖ψ k x‖ ≤ B) ∧
      ∀ x, Tendsto (fun k => ψ k x) atTop (𝓝 (φ x)) := by
  obtain ⟨δ, hδ, K, hK, hKU, _, hsupp⟩ :=
    exists_isCompact_tsupport_mollifyEps_subset hφc hU hφU
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuous hφ
  let ε : ℕ → ℝ := fun k => δ / (k + 1)
  have hε : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hεδ : ∀ k, ε k ≤ δ := fun k => by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  refine ⟨K, B, fun k => mollifyEps (hε k) φ, hK, hKU, ?_, ?_⟩
  · intro k
    refine ⟨mollifyEps_contDiff (hε k) hφ.locallyIntegrable,
      hsupp (ε k) (hε k) (hεδ k), ?_⟩
    intro x
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · apply le_mollifyEps_of_le (hε k) hφ
      intro y
      have hh := hB y
      rw [Real.norm_eq_abs] at hh
      exact (abs_le.mp hh).1
    · apply mollifyEps_le_of_le (hε k) hφ
      intro y
      have hh := hB y
      rw [Real.norm_eq_abs] at hh
      exact (abs_le.mp hh).2
  · exact tendsto_mollifyEps_of_continuous hε hεlim hφ
