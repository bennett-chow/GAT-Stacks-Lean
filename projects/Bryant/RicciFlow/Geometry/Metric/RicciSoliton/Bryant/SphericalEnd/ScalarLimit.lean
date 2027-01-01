/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RadialSlope
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ScalarResidual

/-! # Scalar curvature on a cylindrical end in dimension four

Bamler–Chow–Deng–Ma–Zhang, Proposition 3.16, following Brendle. The two scale-invariant
curvature limits in equation (3.19) determine the leading scalar coefficient. The normal
flow uses potential height as time, and estimates are uniform on the whole sphere.
-/

open Set Filter Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle

noncomputable section
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The cylindrical limits of the scalar Laplacian and squared Ricci norm imply
`f R → 3/2` in the normal-flow chart of a Hamilton-normalized steady soliton. -/
theorem scalar_leading_of_cylindrical_curvature (C : NormalEndChart g f)
    (hs : gradientRicciSoliton g (-f) 0)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) L∞ (𝓝 0))
    (hpos : ∀ᶠ x in L∞, 0 < metricScalarAt g (C.chart x))
    (hlap : Tendsto (fun x => ΔG g ⟨metricScalarAt g, metricScalar_smooth g⟩ (C.chart x) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 0))
    (hric : Tendsto (fun x => normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) /
      metricScalarAt g (C.chart x) ^ 2) L∞ (𝓝 (1 / 3 : ℝ))) :
    Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)) := by
  let R : C^∞⟮I₄, M; ℝ⟯ := ⟨metricScalarAt g, metricScalar_smooth g⟩
  let u := fun x : Euc 4 => R (C.chart x)
  let v := fun x : Euc 4 => (1 - u x)⁻¹ * (ΔG g R (C.chart x) / u x ^ 2 +
    2 * (normSq0S g (C.chart x) 2 (metricRicciAt g (C.chart x)) / u x ^ 2))
  have hlim : Tendsto v L∞ (𝓝 (2 / 3 : ℝ)) := by
    have hspeed := (tendsto_const_nhds (x := (1 : ℝ))).sub hR
    rw [sub_zero] at hspeed
    have h := (hspeed.inv₀ one_ne_zero).mul
      (hlap.add ((tendsto_const_nhds (x := (2 : ℝ))).mul hric))
    convert h using 1
    norm_num
  have hN : Tendsto (norm : Euc 4 → ℝ) L∞ atTop := tendsto_comap
  have hsrc := hN.eventually (eventually_gt_atTop C.start)
  have hcont : ∀ᶠ x in L∞, ContinuousAt (fun y => (u y)⁻¹) x := by
    filter_upwards [hsrc, hpos] with x hx hposx
    exact (R.contMDiff.continuous.continuousAt.comp (C.chart.contMDiffOn.continuousOn.continuousAt
      (C.chart.open_source.mem_nhds ((C.source_iff x).mpr hx)))).inv₀ hposx.ne'
  have hd : ∀ᶠ s : ℝ in atTop, ∀ θ : Euc 4, ‖θ‖ = 1 →
      HasDerivAt (fun t : ℝ => (u (t • θ))⁻¹) (v (s • θ)) s := by
    filter_upwards [eventually_gt_atTop C.start, eventually_comap.mp hpos] with s hst hp
    intro θ hθ
    let p := C.chart (s • θ)
    have hr : 0 < R p := hp (s • θ) (by
      simp [norm_smul, hθ, abs_of_pos (C.start_pos.trans hst)])
    have hsol := gradientRicciSoliton_weightedLaplacian_scalar hs p
    change weightedLaplacian g (-f) R p = _ at hsol
    have hn : gradFun g (⇑(-f)) p = -gradFun g f p :=
      Connection.gradFun_neg g (f.contMDiff.mdifferentiable (by simp) p)
    rw [weightedLaplacian_apply, hn, map_neg, neg_apply, sub_neg_eq_add, zero_mul, zero_sub,
      g.symm p (gradFun g f p) (gradFun g R p), inner_gradFun] at hsol
    have hde : BryantComparison.dEval R p (gradFun g f p) =
        -(ΔG g R p + 2 * normSq0S g p 2 (metricRicciAt g p)) := by
      calc
        _ = -(2 * normSq0S g p 2 (metricRicciAt g p)) - ΔG g R p := eq_sub_of_add_eq' hsol
        _ = _ := by ring
    apply ((C.ray_derivative R hst hθ).inv hr.ne').congr_deriv
    change -((1 - R p)⁻¹ * BryantComparison.dEval R p (gradFun g f p)) / R p ^ 2 = _
    rw [hde]
    dsimp only [v, u]
    change _ = (1 - R p)⁻¹ * (ΔG g R p / R p ^ 2 +
      2 * (normSq0S g p 2 (metricRicciAt g p) / R p ^ 2))
    ring
  have hrecip := (tendsto_div_norm_of_radial_deriv hcont hd hlim).inv₀ (by norm_num)
  convert hrecip using 1
  · ext x
    simp [u, R, inv_div, div_inv_eq_mul]
  · norm_num

end BryantBlueprint.NormalEndChart
