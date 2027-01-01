/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSignedTransfer

/-! # Smooth primitive with a compactly supported second derivative -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- An integrated transition with monotone increments at every width. -/
def nativeSmoothRampContract : Prop :=
  ∃ (B : ℝ) (ρ σ : ℝ → ℝ), 1 ≤ B ∧ ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ σ ∧
    deriv ρ = σ ∧ Monotone σ ∧
    (∀ x, σ x ∈ Icc 0 1 ∧ deriv σ x ∈ Icc 0 B ∧
      (x ≤ 0 → ρ x = 0 ∧ σ x = 0) ∧ (1 ≤ x → ρ x = x - 1 + ρ 1 ∧ σ x = 1) ∧
      (x ∉ Icc 0 1 → deriv σ x = 0)) ∧
    (∀ x y, x ≤ y → 0 ≤ ρ y - ρ x ∧ ρ y - ρ x ≤ y - x) ∧
    ∀ d : ℝ, 0 ≤ d → Monotone (fun x => ρ (x + d) - ρ x)

private lemma transition_flat (x : ℝ) (hx : x ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  rcases not_and_or.mp (show ¬ (0 ≤ x ∧ x ≤ 1) from hx) with h | h
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (gt_mem_nhds (lt_of_not_ge h)).mono fun _ hy =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [he.deriv_eq, deriv_const']
  · have he : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (lt_mem_nhds (lt_of_not_ge h)).mono fun _ hy =>
        Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [he.deriv_eq, deriv_const']

/-- Integrate the smooth step once. Monotonicity of every increment
will give the sign of the transverse second difference. -/
theorem native_smooth_ramp : nativeSmoothRampContract := by
  let σ := Real.smoothTransition
  let ρ := fun x : ℝ => ∫ t in (0 : ℝ)..x, σ t
  have hs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hc := hs.continuous
  have hd (x : ℝ) : HasDerivAt ρ (σ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : deriv ρ = σ := funext fun x => (hd x).deriv
  have hp : ContDiff ℝ ∞ ρ := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt, he.symm ▸ hs⟩
  have hsm : Monotone σ := Real.smoothTransition.monotone
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hs.continuous_deriv (by simp)).continuousOn
  refine ⟨max 1 K, ρ, σ, le_max_left _ _, hp, hs, he, hsm, ?_, ?_, ?_⟩
  · intro x
    refine ⟨⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩,
      ⟨hsm.deriv_nonneg, ?_⟩, ?_, ?_, transition_flat x⟩
    · by_cases h : x ∈ Icc (0 : ℝ) 1
      · exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
          ((hK x h).trans (le_max_right _ _)))
      rw [show deriv σ x = 0 from transition_flat x h]
      exact zero_le_one.trans (le_max_left _ _)
    · intro hx
      refine ⟨?_, Real.smoothTransition.zero_of_nonpos hx⟩
      have ht : EqOn σ (fun _ => (0 : ℝ)) (uIcc 0 x) := by
        rw [uIcc_of_ge hx]
        exact fun _ hy => Real.smoothTransition.zero_of_nonpos hy.2
      unfold ρ
      rw [intervalIntegral.integral_congr ht, intervalIntegral.integral_zero]
    · intro hx
      refine ⟨?_, Real.smoothTransition.one_of_one_le hx⟩
      have ht : EqOn σ (fun _ => (1 : ℝ)) (uIcc 1 x) := by
        rw [uIcc_of_le hx]
        exact fun _ hy => Real.smoothTransition.one_of_one_le hy.1
      unfold ρ
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 x),
        intervalIntegral.integral_congr ht, intervalIntegral.integral_const,
        smul_eq_mul, mul_one, add_comm]
  · intro x y hxy
    have h₁ : Monotone ρ :=
      monotone_of_hasDerivAt_nonneg hd Real.smoothTransition.nonneg
    have h₂ : Monotone (fun t => t - ρ t) :=
      monotone_of_hasDerivAt_nonneg (f' := fun t => 1 - σ t)
        (fun t => (hasDerivAt_id' t).sub (hd t))
        (fun t => sub_nonneg.mpr (Real.smoothTransition.le_one t))
    have ht : x - ρ x ≤ y - ρ y := h₂ hxy
    exact ⟨sub_nonneg.mpr (h₁ hxy), by linarith only [ht]⟩
  intro d hd'
  refine monotone_of_hasDerivAt_nonneg (f' := fun t => σ (t + d) - σ t) ?_
    (fun t => sub_nonneg.mpr (hsm (le_add_of_nonneg_right hd')))
  intro t
  have h := (hd (t + d)).comp t ((hasDerivAt_id' t).add_const d)
  rw [mul_one] at h
  exact h.sub (hd t)

end DifferentialGeometry.PDE.RicciFlow
end
