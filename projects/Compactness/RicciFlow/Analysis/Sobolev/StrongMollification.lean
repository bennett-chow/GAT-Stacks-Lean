/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.LipschitzApproximation
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Support
import DifferentialGeometry.Analysis.Sobolev.Euclidean.LocallyLipschitz.CompactSupport
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Nonnegative compact-support smoothing with uniform and strong derivative convergence

One actual mollifier sequence preserves nonnegativity and a common Lipschitz
constant, stays in one compact subset of the prescribed open region, converges
uniformly, and has derivatives converging almost everywhere and strongly in
squared norm integral. The construction works in every Euclidean dimension.

The pinned approximation theorem exports only L1 conclusions. The stronger
conclusions here are proved from its underlying actual mollifier estimates,
not inferred from the L1 statement. Dominated convergence uses the uniform
squared derivative bound on the common finite-volume compact set.

This is the Euclidean producer. Manifold chart transport, metric-volume
comparison and finite partition assembly remain separate obligations.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory):
`exists_nonneg_smooth_compactSupport_uniform_sq_gradient_approx` from
`exists_nonneg_smooth_compactSupport_approx_of_locallyLipschitz` in
`Analysis/Sobolev/Tools/Mollification/NonnegativeApproximation.lean`; private
`integrable_sq_norm_fderiv_of_lipschitzWith_hasCompactSupport`, private
`integrable_sq_norm_fderiv_sub_of_lipschitzWith_hasCompactSupport` from private
`integrable_fderiv_of_lipschitzWith_hasCompactSupport` in
`Analysis/Sobolev/Tools/Mollification/NonnegativeApproximation.lean`;
`tendsto_integral_sq_norm_fderiv_mollifyEps_sub` from
`tendsto_integral_norm_fderiv_mollifyEps_sub_of_lipschitzWith` in
`Analysis/Sobolev/Tools/Mollification/LipschitzApproximation.lean`. Changes: the `L¹` norm of the
gradient is replaced by the square of its `L²` norm, and a uniform bound is added.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual mollifications of a globally Lipschitz function converge uniformly for any
positive radius family tending to zero. -/
theorem tendstoUniformly_mollifyEps_of_lipschitzWith
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε l (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
    TendstoUniformly (fun n => mollifyEps (hε n) u) u l := by
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  have hlim : Tendsto (fun n => (C : ℝ) * ε n) l (𝓝 0) := by
    simpa only [mul_zero] using hεlim.const_mul (C : ℝ)
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
  intro x
  have hb := norm_mollifyEps_sub_le_of_holderWith (hε n) zero_lt_one hu.holderWith x
  simp only [NNReal.coe_one, Real.rpow_one] at hb
  rw [dist_comm, dist_eq_norm]
  exact hb.trans_lt hn

/-- Squared derivative errors of actual mollifications tend to zero on every
finite-volume measurable restriction, by a.e. derivative convergence and a uniform bound. -/
theorem tendsto_integral_sq_norm_fderiv_mollifyEps_sub
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u)
    {s : Set E} [IsFiniteMeasure (volume.restrict s)] :
    Tendsto (fun n => ∫ x in s, ‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖ ^ 2)
      atTop (𝓝 0) := by
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun x => ‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖ ^ 2)
      (volume.restrict s) :=
    (((measurable_fderiv ℝ _).sub (measurable_fderiv ℝ _)).norm.pow_const 2).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ x ∂volume.restrict s,
      ‖‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖ ^ 2‖ ≤ (2 * (C : ℝ)) ^ 2 := by
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (norm_sub_le _ _).trans (by
      have h₁ := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_mollifyEps (hε n) hu) (x₀ := x)
      have h₂ := norm_fderiv_le_of_lipschitz ℝ hu (x₀ := x)
      linarith only [h₁, h₂])
  have hl : ∀ᵐ x ∂volume.restrict s, Tendsto
      (fun n => ‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_mono Measure.restrict_le_self
      (ae_tendsto_fderiv_mollifyEps_of_lipschitzWith hε hεlim hu)] with x hx
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((hx.sub (tendsto_const_nhds (x := fderiv ℝ u x))).norm.pow 2)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := volume.restrict s) (fun _ : E => (2 * (C : ℝ)) ^ 2) hm (integrable_const _) hb hl

private theorem integrable_sq_norm_fderiv_of_lipschitzWith_hasCompactSupport
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) (huc : HasCompactSupport u) :
    Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume := by
  have hi : Integrable ((tsupport u).indicator (fun _ : E => (C : ℝ) ^ 2)) volume :=
    (integrableOn_const huc.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport u).measurableSet
  refine hi.mono' ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ tsupport u
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hu) 2
  · rw [Set.indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hx, norm_zero]
    norm_num

private theorem integrable_sq_norm_fderiv_sub_of_lipschitzWith_hasCompactSupport
    {u v : E → ℝ} {C D : ℝ≥0} (hu : LipschitzWith C u) (hv : LipschitzWith D v)
    (huc : HasCompactSupport u) (hvc : HasCompactSupport v) :
    Integrable (fun x => ‖fderiv ℝ v x - fderiv ℝ u x‖ ^ 2) volume := by
  let K := tsupport u ∪ tsupport v
  have hK : IsCompact K := huc.union hvc
  have hi : Integrable (K.indicator (fun _ : E => ((C : ℝ) + D) ^ 2)) volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine hi.mono'
    (((measurable_fderiv ℝ v).sub (measurable_fderiv ℝ u)).norm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ K
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have h₁ := norm_fderiv_le_of_lipschitz ℝ hu (x₀ := x)
    have h₂ := norm_fderiv_le_of_lipschitz ℝ hv (x₀ := x)
    exact (norm_sub_le _ _).trans (by linarith only [h₁, h₂])
  · have hxu : x ∉ tsupport u := fun h => hx (Or.inl h)
    have hxv : x ∉ tsupport v := fun h => hx (Or.inr h)
    rw [Set.indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hxu,
      fderiv_of_notMem_tsupport ℝ hxv]
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]

/-- Construct one nonnegative smooth sequence with a common compact support and Lipschitz
constant, uniform convergence, a.e. derivative convergence and strong squared-gradient
convergence. Squared derivatives and their differences are integrable. -/
theorem exists_nonneg_smooth_compactSupport_uniform_sq_gradient_approx
    {u : E → ℝ} (hu : LocallyLipschitz u) (huc : HasCompactSupport u)
    (hunonneg : ∀ x, 0 ≤ u x) {Ω : Set E} (hΩ : IsOpen Ω) (hsupport : tsupport u ⊆ Ω) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧ tsupport u ⊆ K ∧
      Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) volume ∧
      ∃ C : ℝ≥0, LipschitzWith C u ∧ ∃ v : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ tsupport (v n) ⊆ K ∧
          (∀ x, 0 ≤ v n x) ∧ LipschitzWith C (v n) ∧
          Integrable (fun x => ‖fderiv ℝ (v n) x‖ ^ 2) volume ∧
          Integrable (fun x => ‖fderiv ℝ (v n) x - fderiv ℝ u x‖ ^ 2) volume) ∧
        TendstoUniformly v u atTop ∧
        (∀ᵐ x ∂volume, Tendsto (fun n => fderiv ℝ (v n) x) atTop (𝓝 (fderiv ℝ u x))) ∧
        Tendsto (fun n => ∫ x, ‖fderiv ℝ (v n) x - fderiv ℝ u x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Euclidean.exists_lipschitzWith_of_locallyLipschitz_hasCompactSupport hu huc
  obtain ⟨δ, hδ, K, hK, hKΩ, huK, hmollK⟩ :=
    exists_isCompact_tsupport_mollifyEps_subset huc hΩ hsupport
  let ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεδ (n : ℕ) : ε n ≤ δ := by
    exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  let v : ℕ → E → ℝ := fun n => mollifyEps (hε n) u
  have hvK (n : ℕ) : tsupport (v n) ⊆ K := hmollK (ε n) (hε n) (hεδ n)
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  refine ⟨K, hK, hKΩ, huK,
    integrable_sq_norm_fderiv_of_lipschitzWith_hasCompactSupport hC huc, C, hC, v, ?_,
    tendstoUniformly_mollifyEps_of_lipschitzWith hε hεlim hC,
    ae_tendsto_fderiv_mollifyEps_of_lipschitzWith hε hεlim hC, ?_⟩
  · intro n
    have hvsmooth := mollifyEps_contDiff (hε n) hu.continuous.locallyIntegrable
    have hvc := mollifyEps_hasCompactSupport (hε n) huc
    have hvlip := lipschitzWith_mollifyEps (hε n) hC
    exact ⟨hvsmooth, hvK n, mollifyEps_nonneg (hε n) hunonneg, hvlip,
      integrable_sq_norm_fderiv_of_lipschitzWith_hasCompactSupport hvlip hvc,
      integrable_sq_norm_fderiv_sub_of_lipschitzWith_hasCompactSupport hC hvlip huc hvc⟩
  · have hlim := tendsto_integral_sq_norm_fderiv_mollifyEps_sub (s := K) hε hεlim hC
    apply hlim.congr
    intro n
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hux := fderiv_of_notMem_tsupport ℝ (fun h => hx (huK h))
    have hvx := fderiv_of_notMem_tsupport ℝ (fun h => hx (hvK n h))
    simp only [v] at hvx
    simp only [hux, hvx, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]

end RicciFlow.Analysis.Sobolev
