/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ChartGram
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.RadialDifferential

/-! # Exact mixed strain in Cartesian potential coordinates

Write `n=x/|x|`, `v=⟨n,W⟩`, and `V=(W-v n)/|x|`. For a radial-normal metric with
`G(n,z)=a⟨n,z⟩`, the identity is `h(n,z)=|x| G(∂ₙV,z)+a dᵥ(z)` when `z ⟂ n`.
All derivatives in this file are actual Fréchet derivatives on the Euclidean exterior.
-/

noncomputable section
open Filter
open scoped Topology RealInnerProductSpace

namespace BryantBlueprint

abbrev CartesianBilinear := Euc 4 →L[ℝ] Euc 4 →L[ℝ] ℝ

/-- Coordinate Lie derivative of a metric field in fixed Cartesian slots. -/
def cartesianStrain (G : Euc 4 → CartesianBilinear) (W : Euc 4 → Euc 4)
    (x v w : Euc 4) : ℝ :=
  fderiv ℝ (fun y => G y v w) x (W x) +
    G x (fderiv ℝ W x v) w + G x v (fderiv ℝ W x w)

/-- The scalar radial action of a field in potential coordinates. -/
def radialFieldAction (W : Euc 4 → Euc 4) (x : Euc 4) : ℝ :=
  inner ℝ (radialDirection x) (W x)

/-- Its angular component expressed as a field on the unit sphere. -/
def angularField (W : Euc 4 → Euc 4) (x : Euc 4) : Euc 4 :=
  ‖x‖⁻¹ • (W x - radialFieldAction W x • radialDirection x)

theorem fderiv_radialDirection_apply {x : Euc 4} (hx : 0 < ‖x‖) (v : Euc 4) :
    fderiv ℝ radialDirection x v =
      ‖x‖⁻¹ • (v - inner ℝ (radialDirection x) v • radialDirection x) := by
  have hfun : radialDirection = radialMap (fun _ => 1) := by
    ext y
    simp [radialDirection, radialMap]
  rw [hfun, fderiv_radialMap_apply hx (hasDerivAt_const _ (1 : ℝ))]
  simp [radialAction, smul_sub, smul_smul, ← hfun]
  module

theorem differentiableAt_radialDirection {x : Euc 4} (hx : 0 < ‖x‖) :
    DifferentiableAt ℝ radialDirection x :=
  ((hasFDerivAt_euclidean_norm hx).differentiableAt.inv hx.ne').smul differentiableAt_id

private theorem fderiv_bilinearField (G : Euc 4 → CartesianBilinear)
    (U V : Euc 4 → Euc 4) {x : Euc 4} (hG : DifferentiableAt ℝ G x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) (z : Euc 4) :
    fderiv ℝ (fun y => G y (U y) (V y)) x z =
      G x (U x) (fderiv ℝ V x z) + G x (fderiv ℝ U x z) (V x) +
        fderiv ℝ G x z (U x) (V x) := by
  rw [fderiv_clm_apply (hG.clm_apply hU) hV, fderiv_clm_apply hG hU]
  simp [add_assoc]

private theorem fderiv_radialFieldAction (W : Euc 4 → Euc 4) {x : Euc 4}
    (hx : 0 < ‖x‖) (hW : DifferentiableAt ℝ W x) (z : Euc 4) :
    fderiv ℝ (radialFieldAction W) x z =
      inner ℝ (fderiv ℝ radialDirection x z) (W x) +
        inner ℝ (radialDirection x) (fderiv ℝ W x z) := by
  change fderiv ℝ (fun y => inner ℝ (radialDirection y) (W y)) x z = _
  rw [((differentiableAt_radialDirection hx).hasFDerivAt.inner ℝ hW.hasFDerivAt).fderiv]
  change inner ℝ (radialDirection x) (fderiv ℝ W x z) +
    inner ℝ (fderiv ℝ radialDirection x z) (W x) = _
  exact add_comm _ _

private theorem radial_field_decomposition (W : Euc 4 → Euc 4) {x : Euc 4}
    (hx : 0 < ‖x‖) : W x = ‖x‖ • angularField W x + radialFieldAction W x • radialDirection x := by
  simp [angularField, smul_smul, hx.ne']

/-- The radial derivative of the full vector splits into a radial term, the previously
removed angular value, and the scaled radial derivative of that angular value. -/
theorem fderiv_field_radial (W : Euc 4 → Euc 4) {x : Euc 4} (hx : 0 < ‖x‖)
    (hW : DifferentiableAt ℝ W x) :
    fderiv ℝ W x (radialDirection x) =
      fderiv ℝ (radialFieldAction W) x (radialDirection x) • radialDirection x +
      angularField W x + ‖x‖ • fderiv ℝ (angularField W) x (radialDirection x) := by
  let n := radialDirection x
  let v := radialFieldAction W
  let V := angularField W
  have hn := differentiableAt_radialDirection hx
  have hdv : DifferentiableAt ℝ v x := hn.inner ℝ hW
  have hnorm := (hasFDerivAt_euclidean_norm hx).differentiableAt
  have hdV : DifferentiableAt ℝ V x := (hnorm.inv hx.ne').smul (hW.sub (hdv.smul hn))
  have heq : W =ᶠ[𝓝 x] fun y => ‖y‖ • V y + v y • radialDirection y := by
    filter_upwards [((isOpen_lt continuous_const continuous_norm).mem_nhds hx)] with y hy
    exact radial_field_decomposition W hy
  have hd := congrArg (fun L : Euc 4 →L[ℝ] Euc 4 => L n) heq.fderiv_eq
  change fderiv ℝ W x n =
    fderiv ℝ ((fun y => ‖y‖ • V y) + fun y => v y • radialDirection y) x n at hd
  rw [(((hasFDerivAt_euclidean_norm hx).fun_smul hdV.hasFDerivAt).add
    (hdv.hasFDerivAt.fun_smul hn.hasFDerivAt)).fderiv] at hd
  have hunn : inner ℝ n n = 1 := by simp [n, norm_radialDirection hx]
  have hnr : fderiv ℝ radialDirection x n = 0 := by
    rw [fderiv_radialDirection_apply hx, show radialDirection x = n from rfl, hunn]
    simp
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, show radialDirection x = n from rfl, hunn, hnr, one_smul,
    smul_zero] at hd
  exact hd.trans (by change _ = _ + V x + ‖x‖ • fderiv ℝ V x n; abel)

/-- The mixed normal-transport identity in Cartesian coordinates. The radial-normal
orthogonality is a neighborhood condition so it may be differentiated. -/
theorem cartesianStrain_mixed (G : Euc 4 → CartesianBilinear) (a : Euc 4 → ℝ)
    (W : Euc 4 → Euc 4) {x : Euc 4} (hx : 0 < ‖x‖)
    (hG : DifferentiableAt ℝ G x) (ha : DifferentiableAt ℝ a x) (hW : DifferentiableAt ℝ W x)
    (hnormal : ∀ᶠ y in 𝓝 x, ∀ z, G y (radialDirection y) z =
      a y * inner ℝ (radialDirection y) z)
    (z : Euc 4) (hz : inner ℝ (radialDirection x) z = 0) :
    cartesianStrain G W x (radialDirection x) z =
      ‖x‖ * G x (fderiv ℝ (angularField W) x (radialDirection x)) z +
        a x * fderiv ℝ (radialFieldAction W) x z := by
  let n := radialDirection x
  let V := angularField W
  have hn := differentiableAt_radialDirection hx
  have hinner : fderiv ℝ (fun y => inner ℝ (radialDirection y) z) x (W x) =
      inner ℝ (fderiv ℝ radialDirection x (W x)) z := by
    rw [(hn.hasFDerivAt.inner ℝ (hasFDerivAt_const z x)).fderiv]
    change inner ℝ (radialDirection x) (0 : Euc 4) + _ = _
    simp
  have he : (fun y => G y (radialDirection y) z) =ᶠ[𝓝 x]
      fun y => a y * inner ℝ (radialDirection y) z := hnormal.mono (fun y hy => hy z)
  have heq := he.fderiv_eq (𝕜 := ℝ)
  have hdiff := congrArg (fun L : Euc 4 →L[ℝ] ℝ => L (W x)) heq
  change fderiv ℝ (fun y => G y (radialDirection y) z) x (W x) =
    fderiv ℝ (a * (fun y => inner ℝ (radialDirection y) z)) x (W x) at hdiff
  rw [fderiv_bilinearField G radialDirection (fun _ => z) hG hn (differentiableAt_const _),
    (ha.hasFDerivAt.mul ((hn.inner ℝ (differentiableAt_const z)).hasFDerivAt)).fderiv] at hdiff
  simp only [add_apply, smul_apply, smul_eq_mul, hz, zero_mul, add_zero] at hdiff
  rw [hinner] at hdiff
  have hdW : fderiv ℝ radialDirection x (W x) = V x := fderiv_radialDirection_apply hx _
  have hdz : fderiv ℝ radialDirection x z = ‖x‖⁻¹ • z := by
    rw [fderiv_radialDirection_apply hx, hz, zero_smul, sub_zero]
  have hp : inner ℝ (fderiv ℝ radialDirection x z) (W x) = inner ℝ (V x) z := by
    rw [hdz]
    change inner ℝ (‖x‖⁻¹ • z) (W x) =
      inner ℝ (‖x‖⁻¹ • (W x - radialFieldAction W x • radialDirection x)) z
    simp [real_inner_smul_left, inner_sub_left, hz, real_inner_comm z (W x)]
  rw [hdW] at hdiff
  have hnorm := hnormal.self_of_nhds
  have hGz : G x (radialDirection x) z = 0 := by rw [hnorm, hz, mul_zero]
  have hfixed := fderiv_bilinearField G (fun _ => n) (fun _ => z) hG
    (differentiableAt_const _) (differentiableAt_const _) (W x)
  simp only [fderiv_const_apply, zero_apply, map_zero, add_zero, zero_add] at hfixed
  rw [cartesianStrain, show radialDirection x = n from rfl, hfixed,
    show fderiv ℝ W x n = _ from fderiv_field_radial W hx hW]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hGz, mul_zero, zero_add]
  rw [show G x n (fderiv ℝ W x z) = _ from hnorm _, fderiv_radialFieldAction W hx hW, hp]
  simp only [fderiv_const_apply, zero_apply, map_zero, zero_add] at hdiff
  dsimp only [n, V] at *
  linarith only [hdiff]

end BryantBlueprint
