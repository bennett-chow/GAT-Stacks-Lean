/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/

import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.HeightTranslation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Blowdown.DilationLie

/-! # Time evolution in the explicit moving soliton end chart

The tensor at the tested time is represented by a smooth field in Euclidean
coordinates. Equality of this representative with the pulled-back tensor is
required only as a germ at the tested point. The time derivative follows
by differentiating the explicit dilation identity.
-/

noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "EuTwo" => Tensor0SField (I := I₄) (M := Euc 4) (n := ∞) 2
local notation "EuVec" => ContMDiffSection I₄ (Euc 4) ∞ (TangentSpace I₄ : Euc 4 → Type _)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Generator of the normal-coordinate time evolution at the specified scale. -/
def normalClockVector (r : ℝ) : EuVec :=
  smoothSmul (fun _ => -Real.sqrt r) contMDiff_const euclideanEuler

theorem normalClockVector_lie (r : ℝ) (G : SmoothRiemannianMetric I₄ (Euc 4))
    (U : EuTwo) (y u v : Euc 4) :
    tensorLieAlong G U (normalClockVector r) y u v = -Real.sqrt r *
      (fderiv ℝ (fun z : Euc 4 => U z (vec2 (I := I₄) u v)) y y +
        2 * U y (vec2 (I := I₄) u v)) := by
  rw [normalClockVector, tensorLieAlong_smul G U euclideanEuler (fun _ => -Real.sqrt r)
    contMDiff_const y u v, mvfderiv_const, tensorLieAlong_euler]
  change _ + (0 : ℝ) * _ + (0 : ℝ) * _ = _
  ring

theorem normalMovingTensor_hasDerivAt (C : NormalEndChart g f) {r : ℝ} (hr : 0 < r) (m t : ℝ)
    (A : Tensor0SField (I := I₄) (M := M) (n := ∞) 2) {y : Euc 4} (hy : y ≠ 0)
    (hc : logPolarMap r t y ∈ C.chart.source) (G : SmoothRiemannianMetric I₄ (Euc 4))
    (U : EuTwo) (u v : Euc 4)
    (he : ∀ᶠ z in 𝓝 y, normalMovingTensor C r m t A z u v = U z (vec2 (I := I₄) u v)) :
    HasDerivAt (fun s => normalMovingTensor C r m s A y u v)
      (tensorLieAlong G U (normalClockVector r) y u v) t := by
  let F (z : Euc 4) := U z (vec2 (I := I₄) u v)
  let k := clockDilation r t
  have hkt : k t = 1 := by simp [k, clockDilation]
  have hk : HasDerivAt k (-Real.sqrt r) t := by
    have h := (((hasDerivAt_id t).sub_const t).const_mul (-Real.sqrt r)).exp
    change HasDerivAt (fun s => Real.exp (-Real.sqrt r * (s - t))) (-Real.sqrt r) t
    simpa using h
  have hkx₀ := hk.smul_const y
  have hx : k t • y = y := by rw [hkt, one_smul]
  have hxT : Tendsto (fun s => k s • y) (𝓝 t) (𝓝 y) := by
    simpa only [hkt, one_smul] using hkx₀.continuousAt.tendsto
  have hF : DifferentiableAt ℝ F (k t • y) := (tensorComponent_contDiff U u v).differentiable
    (by simp) _
  have hd := ((hk.pow 2).mul (hF.hasFDerivAt.comp_hasDerivAt t hkx₀))
  have htC : ContinuousAt (fun s => logPolarMap r s y) t := by
    simp_rw [logPolarMap_eq]
    exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).add
      continuousAt_const).smul continuousAt_const
  have hv : ∀ᶠ s in 𝓝 t, normalMovingTensor C r m s A y u v = k s ^ 2 * F (k s • y) := by
    filter_upwards [htC.preimage_mem_nhds (C.chart.open_source.mem_nhds hc), hxT he] with s hs hs'
    rw [normalMovingTensor_clock_shift C hr m t s A hy hs u v]
    exact congrArg (fun q => k s ^ 2 * q) hs'
  apply (hd.congr_of_eventuallyEq hv).congr_deriv
  rw [normalClockVector_lie]
  rw [hx, hkt]
  change _ + _ * ((fderiv ℝ F y) (-Real.sqrt r • y)) = _
  rw [map_smul, smul_eq_mul]
  change _ = -Real.sqrt r * ((fderiv ℝ F y) y + 2 * F y)
  simp only [Function.comp_apply, Pi.pow_apply, hkt, one_smul]
  ring

/-- Corrected Lichnerowicz evolution in the actual moving chart, given the
local stationary equation in the pulled-back metric and its gradient
generator. -/
theorem normalMovingTensor_clock_equation (C : NormalEndChart g f) {r : ℝ} (hr : 0 < r) (m t : ℝ)
    (A : Tensor0SField (I := I₄) (M := M) (n := ∞) 2) {y : Euc 4} (hy : y ≠ 0)
    (hc : logPolarMap r t y ∈ C.chart.source) (G : SmoothRiemannianMetric I₄ (Euc 4))
    (U : EuTwo) (X : EuVec) (u v : Euc 4)
    (he : ∀ᶠ z in 𝓝 y, normalMovingTensor C r m t A z u v = U z (vec2 (I := I₄) u v))
    (hpos : 1 - metricScalarAt G y / r ≠ 0)
    (hX : ∀ᶠ z in 𝓝 y, X z = (1 - metricScalarAt G z / r) • normalClockVector r z)
    (hLie : tensorLieAlong G U X y u v = lichnerowiczValue G U y u v) :
    HasDerivAt (fun s => normalMovingTensor C r m s A y u v)
      (normalClockRhs G U r y y u v) t := by
  rw [← tensorLieAlong_normalClock G U X (normalClockVector r) hr y y u v hpos hX rfl hLie]
  exact normalMovingTensor_hasDerivAt C hr m t A hy hc G U u v he

end BryantLaw
