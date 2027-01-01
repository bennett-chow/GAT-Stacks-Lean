/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawCorrection

/-! # Angular limit of the corrected rotation in the Cartesian chart

The one-power lower bound in tangential directions has the scale of a sphere
of radius proportional to the square root of the potential. A bounded metric
distance to the lifted rotation therefore gives an angular error tending to zero.
-/

noncomputable section
open Filter Manifold
open scoped ContDiff Manifold RealInnerProductSpace Topology
open DifferentialGeometry DifferentialGeometry.Geometry
namespace BryantBlueprint

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} {C : NormalEndChart g f} {A : Euc 4 →L[ℝ] Euc 4}

/-- Rescaled displacement on the unit sphere of angles. -/
def angularError (W : Euc 4 → Euc 4) (A : Euc 4 →L[ℝ] Euc 4) (x : Euc 4) : Euc 4 :=
  angularField W x - A (radialDirection x)

omit [T3Space M] [SigmaCompactSpace M] in
theorem norm_angularError_sq_le {W : Euc 4 → Euc 4} {x : Euc 4} (hx : x ∈ C.chart.source)
    (hA : inner ℝ x (A x) = 0) (hc : ∀ z : Euc 4, inner ℝ x z = 0 →
      ‖z‖ ^ 2 ≤ ‖x‖ * C.gram x z z) {B : ℝ} (hW : C.gram x (W x - A x) (W x - A x) ≤ B ^ 2) :
    ‖angularError W A x‖ ^ 2 ≤ B ^ 2 / ‖x‖ := by
  let n := radialDirection x
  let v := radialFieldAction W x
  let P := W x - A x - v • n
  let r := ‖x‖
  have hr : 0 < r := C.start_pos.trans ((C.source_iff x).mp hx)
  have hn : ‖n‖ = 1 := by simp [n, radialDirection, norm_smul, hr.ne', r]
  have hnA : inner ℝ n (A x) = 0 := by simp [n, radialDirection, real_inner_smul_left, hA]
  have hPn : inner ℝ n P = 0 := by
    dsimp only [P]
    rw [inner_sub_right, inner_sub_right, hnA, sub_zero, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn]; simp [v, n, radialFieldAction]
  have hxP : inner ℝ x P = 0 := by
    have he : x = r • n := by dsimp [n, radialDirection, r]; simp [hr.ne', r]
    rw [he, real_inner_smul_left, hPn, mul_zero]
  have hGn := C.radial_inner hx P
  change C.gram x n P = _ * inner ℝ n P at hGn
  rw [hPn, mul_zero] at hGn
  have hG' : C.gram x P n = 0 := (g.symm (C.chart x) _ _).trans hGn
  have hnn : 0 ≤ C.gram x n n := metric_inner_self_nonneg g (C.chart x) _
  have hsplit : W x - A x = P + v • n := by dsimp only [P]; abel
  have hB : C.gram x P P ≤ B ^ 2 := by
    rw [hsplit] at hW
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hGn, hG', mul_zero,
      add_zero, zero_add] at hW
    nlinarith only [hW, mul_nonneg (sq_nonneg v) hnn]
  have hE : angularError W A x = r⁻¹ • P := by
    rw [angularError, angularField, radialDirection, map_smul]
    change r⁻¹ • (W x - v • n) - r⁻¹ • A x = r⁻¹ • (W x - A x - v • n)
    rw [← smul_sub]; congr 1; abel
  rw [hE, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), mul_pow]
  apply (le_div_iff₀ hr).mpr
  have hh := (hc P hxP).trans (mul_le_mul_of_nonneg_left hB hr.le)
  change ‖P‖ ^ 2 ≤ r * B ^ 2 at hh
  field_simp
  exact hh

/-- Law's `O(1)` comparison with the true lifted round field gives precisely the
uniform limit required when integrating the mixed equation from infinity. -/
theorem LawRotationData.angularError_tendsto_of_chart (D : LawRotationData C A)
    (h : PositiveSolitonChart g f) (hg : C.WeakSphericalGeometry)
    (hA : ∀ x, inner ℝ x (A x) = 0) :
    Tendsto (angularError (C.chartField D.corrected) A) L∞ (𝓝 0) := by
  obtain ⟨B, hB, hclose⟩ := D.corrected_close_of_chart h
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hr : Tendsto (norm : Euc 4 → ℝ) L∞ atTop := tendsto_comap
  have ht : Tendsto (fun x : Euc 4 => B ^ 2 / ‖x‖) L∞ (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have ht' := (Real.continuous_sqrt.tendsto 0).comp ht
  rw [Real.sqrt_zero] at ht'
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ ht'
  filter_upwards [hclose, hg.angular_bound, hr.eventually_gt_atTop C.start] with x hx hcx hh
  have hx' := (C.source_iff x).mpr hh
  have hd : mfderiv I₄ I₄ C.chart x (C.chartField D.corrected x - A x) =
      D.corrected (C.chart x) - C.rotationLift A (C.chart x) := by
    rw [C.rotationLift_chart hx']
    exact (map_sub (mfderiv I₄ I₄ C.chart x) (C.chartField D.corrected x) (A x)).trans
      (congrArg (fun z => z - mfderiv I₄ I₄ C.chart x (A x)) (C.chartField_push D.corrected hx'))
  apply Real.le_sqrt_of_sq_le
  apply norm_angularError_sq_le (C := C) hx' (hA x) hcx
  exact (congrArg (fun z : TangentSpace I₄ (C.chart x) => g.inner (C.chart x) z z) hd).le.trans hx

end BryantBlueprint
