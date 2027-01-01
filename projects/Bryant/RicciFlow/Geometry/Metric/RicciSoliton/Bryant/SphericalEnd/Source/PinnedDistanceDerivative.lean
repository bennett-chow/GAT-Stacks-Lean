/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedTerminalDirection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # First variations of actual cylindrical distances to reflected endpoints -/
noncomputable section
open Set Filter Topology DifferentialGeometry Real
open scoped Topology RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

/-- In the native radial zoom coordinates the point-to-endpoint distance
has derivative equal to minus its unit direction paired with the prescribed
terminal displacement. -/
theorem terminalRay_distance_derivative (t : Iio (0 : ℝ)) (o x : RoundCylinder)
    (hl : -1 < angularCos o.1 x.1) (hr : angularCos o.1 x.1 < 1) (w : Euc 4) :
    HasDerivAt (fun h => roundCylinderLength t (terminalRay t o w h) x)
      (-⟪terminalDirection t o x,w⟫) 0 := by
  let R := sliceRadius t
  let v := R⁻¹ • terminalTangential o.1 w
  let d := roundCylinderLength t x o
  let a := ⟪(o.1 : Euc 4),w⟫
  let k := ⟪terminalTangential o.1 x.1,w⟫
  let z := x.2-o.2
  let γ := sphereAngle o.1 x.1
  let σ := angularSin o.1 x.1
  let Y := terminalRay t o w
  have horth : ⟪(o.1 : Euc 4),v⟫ = 0 := by
    dsimp only [v]
    rw [real_inner_smul_right,inner_terminalTangential,mul_zero]
  have hy : HasDerivAt (fun h => ((Y h).1 : Euc 4)) v 0 := linkTangentRay_hasDerivAt _ _ horth
  have hinner : HasDerivAt (fun h => angularCos (Y h).1 x.1) (R⁻¹*k) 0 := by
    have h := hy.inner ℝ (hasDerivAt_const 0 (x.1 : Euc 4))
    rw [inner_zero_right,zero_add,show ⟪v,(x.1 : Euc 4)⟫ = R⁻¹*k by
      rw [show v = _ from rfl,real_inner_smul_left]
      congr 1
      exact (real_inner_comm _ _).trans (terminalTangential_selfAdjoint _ _ _)] at h
    exact h
  have h0 : Y 0 = o := terminalRay_zero _ _ _
  have hAng : HasDerivAt (fun h => sphereAngle (Y h).1 x.1) (-(1/σ)*(R⁻¹*k)) 0 := by
    have houter : HasDerivAt arccos (-(1/σ)) (angularCos (Y 0).1 x.1) := by
      rw [h0]
      exact hasDerivAt_arccos hl.ne' hr.ne
    exact houter.comp 0 hinner
  have hax : HasDerivAt (fun h => (Y h).2-x.2) a 0 := by
    simpa only [Y,terminalRay,a,one_mul,id_eq] using
      (((hasDerivAt_id (0:ℝ)).mul_const a).const_add o.2).sub_const x.2
  have hh := ((hAng.const_mul R).pow 2).add (hax.pow 2)
  have he (h : ℝ) : (R*sphereAngle (Y h).1 x.1)^2 + ((Y h).2-x.2)^2 =
      roundCylinderLength t (Y h) x ^ 2 := (roundCylinderLength_sq ..).symm
  have hsing := (angularSin_pos_of_cos hl hr).ne'
  have hpos := roundCylinderLength_pos_of_angularCos_lt_one t o x hr
  have hsq : (fun h => (R*sphereAngle (Y h).1 x.1)^2 + ((Y h).2-x.2)^2) =
      (fun h => roundCylinderLength t (Y h) x ^ 2) := funext he
  change HasDerivAt (fun h => (R*sphereAngle (Y h).1 x.1)^2 + ((Y h).2-x.2)^2) _ 0 at hh
  rw [hsq] at hh
  have hD := hh.sqrt (by rw [h0,roundCylinderLength_symm]; exact pow_ne_zero _ hpos.ne')
  convert! hD using 1
  · funext h
    exact (sqrt_sq (show 0 ≤ roundCylinderLength t (Y h) x from ENNReal.toReal_nonneg)).symm
  · rw [h0,roundCylinderLength_symm t o x,sqrt_sq hpos.le]
    simp only [terminalDirection,real_inner_smul_left,inner_add_left]
    dsimp only [R,k,σ,a]
    field_simp [hpos.ne',hsing,(sliceRadius_pos t).ne']
    ring

/-- At the reflection of the endpoint the two first differences in the
pinning inequality have the same projection on every terminal displacement. -/
theorem tendsto_terminalRay_symmetric_distance_slopes (t : Iio (0 : ℝ)) (o x : RoundCylinder)
    (hl : -1 < angularCos o.1 x.1) (hr : angularCos o.1 x.1 < 1) (w : Euc 4)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} (h : Tendsto r l (𝓝[≠] 0)) :
    let S := (roundSymmetry o).map x
    let Y := fun i => terminalRay t o w (r i)
    Tendsto (fun i => (roundCylinderLength t S (Y i)-roundCylinderLength t S o)/r i)
      l (𝓝 ⟪terminalDirection t o x,w⟫) ∧
    Tendsto (fun i => (roundCylinderLength t o x-roundCylinderLength t (Y i) x)/r i)
      l (𝓝 ⟪terminalDirection t o x,w⟫) := by
  intro S Y
  have hc : angularCos o.1 S.1 = angularCos o.1 x.1 := by
    dsimp only [S,angularCos,RoundMotion.map]
    rw [roundSymmetry_angular_val,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    ring
  have h₁ := ((terminalRay_distance_derivative t o S (hc ▸ hl) (hc ▸ hr) w).tendsto_slope).comp h
  have h₂ := ((terminalRay_distance_derivative t o x hl hr w).tendsto_slope).comp h
  constructor
  · rw [terminalDirection_reflection,inner_neg_left,neg_neg] at h₁
    apply h₁.congr' (Eventually.of_forall (fun i => ?_))
    change slope (fun h => roundCylinderLength t (terminalRay t o w h) S) 0 (r i) = _
    rw [slope_def_field,sub_zero,terminalRay_zero,roundCylinderLength_symm t S (Y i),
      roundCylinderLength_symm t S o]
  · have hneg := h₂.neg
    rw [neg_neg] at hneg
    apply hneg.congr' (Eventually.of_forall (fun i => ?_))
    change -slope (fun h => roundCylinderLength t (terminalRay t o w h) x) 0 (r i) = _
    rw [slope_def_field,sub_zero,terminalRay_zero,← neg_div,neg_sub]

end BryantBlueprint.SphericalEnd
