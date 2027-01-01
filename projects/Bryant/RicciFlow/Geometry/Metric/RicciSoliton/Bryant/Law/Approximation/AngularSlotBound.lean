/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.TransportBound

/-! # Angular slot lengths in the pulled-back Ricci tensor -/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
local notation "L∞" => comap (norm : E₄ → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The end's zeroth curvature estimate in arbitrary coordinate slots. -/
theorem ScaledCurvatureEstimates.ricci_slot_bound (hc : C.ScaledCurvatureEstimates) :
    ∃ A ≥ 0, ∀ᶠ x in L∞, ∀ v w : E₄, ‖x‖ * |C.chartRicci v w x| ≤
      A * (√(C.gram x v v) * √(C.gram x w w)) := by
  obtain ⟨K, hK, hRc⟩ := hc.ricci_decay C
  refine ⟨√K, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hRc, tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx hr
  intro v w
  let y := C.chart x
  let π : E₄ →L[ℝ] TangentSpace I₄ y := mfderiv I₄ I₄ C.chart x
  let Q := metricRicciAt g y
  let L := √(normSq0S g y 2 Q)
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g y
  have hQ : |C.chartRicci v w x| ≤ L * (√(C.gram x v v) * √(C.gram x w w)) := by
    change |ricciTensor g y (π v) (π w)| ≤
      L * (√(g.inner y (π v) (π v)) * √(g.inner y (π w) (π w)))
    rw [← metricRicciAt_apply_eq_ricciTensor]
    simpa [vec2, Fin.prod_univ_two, L, Q] using abs_apply_le_sqrt_normSq0S g y 2 e he Q
      (vec2 (I := I₄) (π v) (π w))
  have ht : ‖x‖ * L ≤ √K := by
    apply (Real.le_sqrt (by positivity) hK).mpr
    rw [mul_pow, show L^2 = _ from Real.sq_sqrt (normSq0S_nonneg g y 2 Q), mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hr)).mp hx
  calc
    _ ≤ ‖x‖ * (L * (√(C.gram x v v) * √(C.gram x w w))) :=
      mul_le_mul_of_nonneg_left hQ hr.le
    _ ≤ _ := by rw [← mul_assoc]; gcongr

omit [T3Space M] in
/-- A unit angular slot has squared intrinsic length at most eight divided by the height. -/
theorem UniformRoundLimit.angular_slot_bound (hr : C.UniformRoundLimit) :
    ∀ᶠ s in atTop, ∀ θ : E₄, ‖θ‖ = 1 → ∀ v : E₄, ‖angularPart θ v‖ ≤ 1 →
      s * C.gram (s • θ) (angularPart θ v) (angularPart θ v) ≤ 8 := by
  filter_upwards [hr 1 one_pos, eventually_gt_atTop (0 : ℝ)] with s h hs
  intro θ hθ v hv
  let P := angularPart θ v
  have he := (abs_le.mp (h θ hθ v v)).2
  rw [real_inner_self_eq_norm_sq] at he
  change s^2 * C.gram (s • θ) P P / (4*s) - ‖P‖^2 ≤ 1 * ‖P‖ * ‖P‖ at he
  have hi : s^2 * C.gram (s • θ) P P / (4*s) ≤ 2*‖P‖^2 := by linarith only [he]
  have hv' : ‖P‖^2 ≤ 1 := by nlinarith only [mul_self_le_mul_self (norm_nonneg P) hv]
  have hi' := (div_le_iff₀ (by positivity : 0 < 4*s)).mp (hi.trans (by linarith : 2*‖P‖^2 ≤ 2))
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [hi']

end BryantBlueprint.NormalEndChart
