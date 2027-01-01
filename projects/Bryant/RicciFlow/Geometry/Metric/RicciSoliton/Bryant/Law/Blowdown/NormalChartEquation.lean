/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.ChartGeometry
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.HeightGradient

/-! # Lichnerowicz equation in Law's explicit blow-down chart

The finite-scale corrected parabolic equation is derived for the actual
pulled-back tensor of a steady soliton with potential `−f`. The metric and
tensor used to evaluate the right-hand side can be any of the smooth chart
representatives on the tested region. No differential equation is required of
the representatives in the cutoff region.
-/

noncomputable section
open Set Filter Bundle Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "EuVec" => ContMDiffSection I₄ (Euc 4) ∞ (TangentSpace I₄ : Euc 4 → Type _)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "MTwo" => Tensor0SField (I := I₄) (M := M) (n := ∞) 2

/-- Canonical soliton generator represented in Euclidean coordinates of the
normal height clock. It is a smooth field for any smooth chart metric. -/
def canonicalNormalVector (G : SmoothRiemannianMetric I₄ (Euc 4)) (r : ℝ) : EuVec :=
  smoothSmul (fun y => 1 - r⁻¹ * metricScalarAt G y)
    (contMDiff_const.sub (contMDiff_const.mul (metricScalar_smooth G))) (normalClockVector r)

set_option backward.isDefEq.respectTransparency false in
theorem PullbackGerm.normal_scalar (C : NormalEndChart g f) {r t m : ℝ} (hr : 0 < r)
    {B : MTwo} {K : Set (Euc 4)} (P : PullbackGerm (normalMovingChart C r t hr)
      (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (m • B) K) (y : P.region) :
    metricScalarAt P.metric (y : Euc 4) / r = metricScalarAt g (P.regionMap y) := by
  rw [P.scalar_eq y.property, metricScalarAt_scaleMetric, inv_inv]
  change r * metricScalarAt g (P.regionMap y) / r = _
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The chart generator is the actual gradient of the restricted soliton
potential in the rescaled pullback metric. -/
theorem PullbackGerm.normal_gradient (C : NormalEndChart g f) {r t m : ℝ} (hr : 0 < r)
    {B : MTwo} {K : Set (Euc 4)} (P : PullbackGerm (normalMovingChart C r t hr)
      (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (m • B) K) (y : P.region) :
    gradFun (P.metric.restrictOpen P.region) ((-f : C^∞⟮I₄, M; ℝ⟯) ∘ P.regionMap) y =
      restrictOpenTangentSection P.region (canonicalNormalVector P.metric r) y := by
  have hd := P.grad_pushforward (-f) y
  let e := P.regionMap_localDiffeomorph.mfderivToContinuousLinearEquiv (by simp) y
  apply e.injective
  have he : e.toContinuousLinearMap = mfderiv I₄ I₄ P.regionMap y :=
    P.regionMap_localDiffeomorph.mfderivToContinuousLinearEquiv_coe (by simp) y
  change e.toContinuousLinearMap _ = e.toContinuousLinearMap _
  rw [he, hd, P.regionMap_deriv, restrictOpenTangentSection_apply]
  have hs := (normalMovingChart_source_iff C hr).mp (P.inside y.property)
  have hcan := normalMovingMap_clock_generator C hr (norm_pos_iff.mpr hs.1) hs.2
  have hsc : r⁻¹ * metricScalarAt P.metric (y : Euc 4) = metricScalarAt g (P.regionMap y) := by
    simpa only [div_eq_inv_mul] using P.normal_scalar C hr y
  rw [canonicalNormalVector, smoothSmul_apply, hsc]
  exact hcan.symm

set_option backward.isDefEq.respectTransparency false in
/-- Corrected parabolic equation for a normalized stable tensor on the actual
moving chart. The sole PDE assumption concerns the original stationary
soliton tensor. -/
theorem normalChart_lichnerowicz_equation [SigmaCompactSpace M] (C : NormalEndChart g f)
    {r t m : ℝ} (hr : 0 < r) {B : MTwo} {K : Set (Euc 4)}
    (hs : gradientRicciSoliton g (-f) 0) (hB : SteadyStabilityEquation g (-f) B)
    (P : PullbackGerm (normalMovingChart C r t hr)
      (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (m • B) K) (y : P.region) (u v : Euc 4) :
    HasDerivAt (fun s => normalMovingTensor C r m s B (y : Euc 4) u v)
      (normalClockRhs P.metric P.tensor r (y : Euc 4) (y : Euc 4) u v) t := by
  let X := canonicalNormalVector P.metric r
  have hgrad := P.normal_gradient C hr
  let G := scaleMetric r⁻¹ (inv_pos.mpr hr) g
  have hs' : gradientRicciSoliton G (-f) 0 := by
    simpa only [zero_div] using gradientRicciSoliton_scaleMetric hs r⁻¹ (inv_pos.mpr hr)
  have hB' : SteadyStabilityEquation G (-f) (m • B) :=
    steadyStability_scaled g (-f) B hB (inv_pos.mpr hr) m
  have hl := P.steadyLie (-f) hs' hB' y u v
  have hX : gradG (P.metric.restrictOpen P.region)
      ((-f : C^∞⟮I₄, M; ℝ⟯).comp ⟨P.regionMap, P.regionMap_localDiffeomorph.contMDiff⟩) =
      restrictOpenTangentSection P.region X := by
    ext1 w
    exact hgrad w
  dsimp only at hl
  rw [hX, tensorLieAlong_restrictOpen, lichnerowiczValue_restrictOpen] at hl
  have hsrc := (normalMovingChart_source_iff C hr).mp (P.inside y.property)
  have hc : logPolarMap r t (y : Euc 4) ∈ C.chart.source := by
    rw [logPolarMap_eq]
    exact C.ray_mem hsrc.2 (norm_radialDirection (norm_pos_iff.mpr hsrc.1))
  apply normalMovingTensor_clock_equation C hr m t B hsrc.1 hc P.metric P.tensor X u v
  · filter_upwards [P.region.isOpen.mem_nhds y.property] with z hz
    have h := P.tensor_eq z hz (vec2 (I := I₄) (x := z) u v)
    apply Eq.trans _ h.symm
    unfold normalMovingTensor
    let d := mfderiv I₄ I₄ (normalMovingMap C r t) z
    apply congrArg (fun slots => m * B (normalMovingMap C r t z) slots)
    change vec2 (I := I₄) (d u) (d v) = fun i => d (vec2 (I := I₄) (x := z) u v i)
    funext i
    fin_cases i <;> rfl
  · rw [P.normal_scalar C hr y]
    exact chart_one_sub_scalar_ne_zero C hc
  · filter_upwards with z
    change (1 - r⁻¹ * metricScalarAt P.metric z) • normalClockVector r z = _
    rw [div_eq_inv_mul]
  · exact hl

end BryantLaw
