/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.NormalizedFieldDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.PuncturedField

/-! # Parallel directions exclude isolated quotient points

The parallel equation in a smooth frame is a first-order linear equation
with coefficients continuous through the chart center. The field itself
is only defined off the center. Normalizing its coordinate length removes
any dependence of the argument on a metric comparison at the puncture.
-/
noncomputable section
open Set Filter NormedSpace
open scoped Topology
namespace BryantOrbifold.Chart
variable {X : Type*} [TopologicalSpace X] (c : Chart X)

/-- A nonvanishing equivariant field with a bound on its relative
derivative excludes nontrivial isotropy at the missing point. -/
theorem subsingleton_of_relative_field_bound (W : V → V) {R C : ℝ} (hR : 0 < R)
    (hW : ∀ z : V, z ≠ 0 → ‖z‖ < R →
      W z ≠ 0 ∧ DifferentiableAt ℝ W z ∧ ‖fderiv ℝ W z‖ ≤ C * ‖W z‖)
    (heq : ∀ γ : c.group, ∀ z : V, z ≠ 0 → ‖z‖ < R → W (γ.val z) = γ.val (W z)) :
    Subsingleton c.group := by
  let U := fun z => normalize (W z)
  apply c.subsingleton_of_punctured_field U (C := C) hR zero_lt_one
  · intro z hz hr
    obtain ⟨hn,hd,hb⟩ := hW z hz hr
    refine ⟨((hd.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hd, ?_⟩
    exact (RicciFlow.Analysis.norm_fderiv_normalize_le hd hn).trans
      ((div_le_iff₀ (norm_pos_iff.mpr hn)).2 hb)
  · intro γ z hz hr
    simp [U, NormedSpace.normalize, heq γ z hz hr]
  · intro z hz hr
    exact (norm_normalize (hW z hz hr).1).ge

/-- No nontrivial isolated chart admits a nonvanishing equivariant parallel
field on its punctured uniformizer. The connection is written in the
linear uniformizing coordinates. Its coefficients extend continuously
across the origin, and its action on the field is the ordinary derivative
with the sign prescribed by the parallel equation. -/
theorem subsingleton_of_punctured_parallel_equation (W : V → V)
    (Γ : V → V →L[ℝ] V →L[ℝ] V) (hΓ : ContinuousAt Γ 0) {R : ℝ} (hR : 0 < R)
    (hpar : ∀ z : V, z ≠ 0 → ‖z‖ < R → W z ≠ 0 ∧ HasFDerivAt W (-(Γ z).flip (W z)) z)
    (heq : ∀ γ : c.group, ∀ z : V, z ≠ 0 → ‖z‖ < R → W (γ.val z) = γ.val (W z)) :
    Subsingleton c.group := by
  let C := ‖Γ 0‖ + 1
  have hb : ∀ᶠ z in 𝓝 (0 : V), ‖Γ z‖ < C := hΓ.norm.eventually_lt_const (lt_add_one _)
  obtain ⟨r,hr,hb'⟩ := Metric.mem_nhds_iff.mp hb
  refine c.subsingleton_of_relative_field_bound W (C := C) (lt_min hR hr) ?_ ?_
  · intro z hz hs
    obtain ⟨hn,hd⟩ := hpar z hz (hs.trans_le (min_le_left _ _))
    refine ⟨hn, hd.differentiableAt, ?_⟩
    have hbz : ‖Γ z‖ < C := hb' (by simpa using hs.trans_le (min_le_right _ _))
    rw [hd.fderiv, norm_neg]
    exact ((Γ z).flip.le_opNorm _).trans (by
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul_of_nonneg_right hbz.le (norm_nonneg _))
  · intro γ z hz hs
    exact heq γ z hz (hs.trans_le (min_le_left _ _))

end BryantOrbifold.Chart
