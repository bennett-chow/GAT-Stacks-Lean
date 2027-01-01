/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Ray
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.TailEstimates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Exact

/-! # The forced scalar equation from exact soliton identities on a fixed ray

At the angular basepoint the comparison error and its normal derivative vanish identically
in the positive potential variable. The remaining terms are its drift Laplacian, its
tangential gradient energy and the squared tangential Ricci shear.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

omit [T3Space M] in
/-- Differential along a normal-flow unit angular ray, with the exact Hamilton speed. -/
theorem ray_derivative (u : C^∞⟮I₄, M; ℝ⟯) {s : ℝ} (hs : C.start < s) {θ : Euc 4}
    (hθ : ‖θ‖ = 1) : HasDerivAt (fun t : ℝ => u (C.chart (t • θ)))
      ((1 - metricScalarAt g (C.chart (s • θ)))⁻¹ *
        BryantComparison.dEval u (C.chart (s • θ)) (gradFun g f (C.chart (s • θ)))) s := by
  let x := s • θ
  have hx : x ∈ C.chart.source := C.ray_mem hs hθ
  have hxnorm : ‖x‖ = s := by simp [x, norm_smul, hθ, abs_of_pos (C.start_pos.trans hs)]
  have hunit : ‖x‖⁻¹ • x = θ := by
    rw [hxnorm, show x = s • θ from rfl, smul_smul, inv_mul_cancel₀ (C.start_pos.trans hs).ne',
      one_smul]
  have hnormal := C.normal x hx
  rw [hunit] at hnormal
  let U : Euc 4 → ℝ := fun y => u (C.chart y)
  have hUs : ContDiffAt ℝ ∞ U x := (u.contMDiff.contMDiffAt.comp x
    (C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hx))).contDiffAt
  have hpath : HasDerivAt (fun t : ℝ => t • θ) θ s := by
    simpa using (hasDerivAt_id s).smul_const θ
  apply ((hUs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hpath).congr_deriv
  have hm := mfderiv_comp_apply x (u.contMDiff.mdifferentiable (by simp) (C.chart x))
    (C.chart.mdifferentiableAt (by simp) hx) θ
  rw [mfderiv_eq_fderiv] at hm
  change fderiv ℝ U x θ = mfderiv I₄ 𝓘(ℝ, ℝ) u (C.chart x) (mfderiv I₄ I₄ C.chart x θ) at hm
  rw [hnormal, map_smul] at hm
  exact hm

/-- The ray derivative of the geometric comparison error vanishes. -/
theorem difference_grad_ray {s : ℝ} (hs : C.start + 3 < s)
    (hR : metricScalarAt g (C.chart (s • north)) < 1) :
    BryantComparison.dEval (BryantComparison.difference g f C.scalarProfile_smooth)
      (C.chart (s • north)) (gradFun g f (C.chart (s • north))) = 0 := by
  let w := BryantComparison.difference g f C.scalarProfile_smooth
  have hd := C.ray_derivative w (by linarith : C.start < s) norm_north
  have he : (fun t : ℝ => w (C.chart (t • north))) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact C.difference_ray (show C.start + 3 < t from ht).le
  have hz := hd.unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq he)
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (sub_pos.mpr hR).ne')

/-- Exact geometric residual on the basepoint ray in any orthonormal gradient frame. -/
theorem scalarResidual_ray (hs : PositiveSolitonChart g f) {s : ℝ} (hst : C.start + 3 < s)
    (q : ℝ) (hq : 0 < q) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ (C.chart (s • north))))
    (hb : BryantComparison.IsMetricOrthonormal g (C.chart (s • north)) b)
    (hX : gradFun g f (C.chart (s • north)) = q • b 0) :
    let p := C.chart (s • north)
    let w := BryantComparison.difference g f C.scalarProfile_smooth
    scalarResidual (C.scalarProfile s) (deriv C.scalarProfile s) (deriv (deriv C.scalarProfile) s) =
      -weightedLaplacian g (-f) w p -
      BryantComparison.tangentEnergy w p b / q ^ 2 - 2 * BryantComparison.shearEnergy g p b := by
  let p := C.chart (s • north)
  let w := BryantComparison.difference g f C.scalarProfile_smooth
  have hnorm : g.inner p (gradFun g f p) (gradFun g f p) = q ^ 2 := by
    rw [hX]
    have hu : g.inner p (b 0) (b 0) = 1 := by simpa using hb 0 0
    simp [map_smul, hu, sq]
  have hlt : metricScalarAt g p < 1 := by linarith [hs.hamilton p, hnorm, sq_pos_of_pos hq]
  have hp : f p = s := C.potential_ray (by linarith) norm_north
  have hr : metricScalarAt g p = C.scalarProfile s := (C.scalarProfile_eq hst.le).symm
  have hzero := C.difference_grad_ray hst hlt
  have hR := BryantComparison.Local.ricci_norm_comparison hs C.scalarProfile_smooth p q hq b hb hX
  have hL := BryantComparison.Local.laplacian_difference hs C.scalarProfile_smooth p
  dsimp only at hR
  change BryantComparison.dEval w p (gradFun g f p) = 0 at hzero
  rw [hzero, zero_div, add_zero, hp, hr] at hR
  rw [hp, hr, hR] at hL
  dsimp only [scalarResidual]
  change _ = -weightedLaplacian g (-f) w p - _ - _
  change weightedLaplacian g (-f) w p = _ at hL
  field_simp [hq.ne'] at hL ⊢
  linarith only [hL]

end BryantBlueprint.NormalEndChart
