/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesConjugateGradient
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesConjugateExamples

/-!
# Lemma 9.15(a) at order `(1, 0)` with a bottom buffer on the static flat plane

A non-vacuity check for `Bamler.StdParabolic.conclA_order_one_buffer`, on the instance of
`StdParabolicEstimatesConjugateExamples`: the static flat plane `ℝ²`, the non-constant conjugate
heat solution `v(t, y) = y₀ / 4`, and `HypA` at `x = 0`, `t = 0`, `r = 1`, `τ = 1`, `α = 1/2`
(`plane_hypA`). The buffer is `δ = 1/16`.

* `plane_gradient_le`: the conclusion `|∇v|(s, y) ≤ gradConstA 2 (1/2) (1/16)` on the buffer
  region `[1/16, 1/8] × B(0, 1/4)`, obtained from `conclA_order_one_buffer`.
* `plane_gradient_pos`: the gradient of `v` does not vanish, so the conclusion bounds a positive
  quantity.
-/

open Set Filter Bundle MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace Bamler.StdParabolic.FlatPlane

/-- **Lemma 9.15(a) at order `(1, 0)` with the buffer `δ = 1/16` on the static flat plane**: for the
non-constant solution `v(t, y) = y₀ / 4`, `|∇v|(s, y) ≤ gradConstA 2 (1/2) (1/16)` for
`s ∈ [1/16, 1/8]` and `‖y‖ < 1/4`. -/
theorem plane_gradient_le {s : ℝ} (hs : s ∈ Icc (1 / 16 : ℝ) (1 / 8)) {y : Plane}
    (hy : ‖y‖ < 1 / 4) :
    mixedDerivNorm planeFlow.base.metric 1 0 linearSolution s y ≤
      gradConstA 2 (1 / 2) (1 / 16) := by
  have hn : 2 ≤ Module.finrank ℝ Plane := by simp
  have h := conclA_order_one_buffer isSolutionOn_planeFlow hn (by norm_num) plane_hypA
    (δ := 1 / 16) (by norm_num) (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (y := y) (by
      change riemannianEDistOf (euclideanMetric (E := Plane)) 0 y < ENNReal.ofReal (1 / 4)
      rw [riemannianEDistOf_plane, edist_dist, dist_comm, dist_zero_right]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hy)
  simpa using h

/-- **The gradient of `v(t, y) = y₀ / 4` does not vanish**: `|∇v|(s, y) > 0` everywhere. -/
theorem plane_gradient_pos (s : ℝ) (y : Plane) :
    0 < mixedDerivNorm planeFlow.base.metric 1 0 linearSolution s y := by
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (linearSolution s) := contDiff_linearSolution.contMDiff
  simp only [mixedDerivNorm, iteratedDeriv_zero]
  rw [funDerivNorm_one _ hsm]
  apply Real.sqrt_pos.mpr
  set X := gradientFun (planeFlow.base.metric s) (linearSolution s) y with hXdef
  have hd : fderiv ℝ (fun z : Plane => (1 / 4 : ℝ) * coord z) y = (1 / 4 : ℝ) • coord :=
    ((coord.hasFDerivAt).const_mul (1 / 4 : ℝ)).fderiv
  set e : TangentSpace (𝓡 2) y := EuclideanSpace.single 0 1
  have hX : (planeFlow.base.metric s).inner y X e = 1 / 4 := by
    rw [hXdef, inner_gradientFun, mvfderiv_real_eq_mfderiv, mfderiv_eq_fderiv]
    change fderiv ℝ (fun z : Plane => (1 / 4 : ℝ) * coord z) y (EuclideanSpace.single 0 1) = _
    rw [hd]
    simp [coord]
  have hne : X ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_apply] at hX
    norm_num at hX
  change 0 < (euclideanMetric (E := Plane)).inner y X X
  have h1 : (euclideanMetric (E := Plane)).inner y X X = @inner ℝ Plane _ X X := rfl
  rw [h1]
  exact real_inner_self_pos.mpr hne

end Bamler.StdParabolic.FlatPlane
