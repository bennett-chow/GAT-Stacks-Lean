/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedSymmetricEndpoints
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedTerminalRay

/-! # Unit covector determined by an endpoint in radial Euclidean coordinates -/
noncomputable section
open Set Filter Topology DifferentialGeometry Real
open scoped Topology RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd

def angularCos (o x : RoundLink) : ℝ := ⟪(o : Euc 4), (x : Euc 4)⟫

def angularSin (o x : RoundLink) : ℝ := √(1-(angularCos o x)^2)

def terminalDirection (t : Iio (0 : ℝ)) (o x : RoundCylinder) : Euc 4 :=
  (roundCylinderLength t x o)⁻¹ •
    ((sliceRadius t*sphereAngle o.1 x.1/angularSin o.1 x.1) • terminalTangential o.1 x.1 +
      (x.2-o.2) • (o.1 : Euc 4))

theorem terminalTangential_selfAdjoint (o : RoundLink) (x w : Euc 4) :
    ⟪x,terminalTangential o w⟫ = ⟪terminalTangential o x,w⟫ := by
  simp only [terminalTangential,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm x (o : Euc 4),mul_comm]

theorem norm_terminalTangential_sq (o x : RoundLink) :
    ‖terminalTangential o x‖^2 = 1 - (angularCos o x)^2 := by
  rw [terminalTangential,norm_sub_sq_real,norm_eq_of_mem_sphere,norm_smul,Real.norm_eq_abs,
    norm_eq_of_mem_sphere, mul_one,sq_abs,real_inner_smul_right,real_inner_comm (x : Euc 4) o]
  dsimp only [angularCos]
  ring_nf
  rw [real_inner_comm (x : Euc 4) o]

theorem roundCylinderLength_symm (t : Iio (0 : ℝ)) (x y : RoundCylinder) :
    roundCylinderLength t x y = roundCylinderLength t y x := by
  unfold roundCylinderLength cylinderSliceEDist
  rw [DifferentialGeometry.riemannianEDistOf_comm]

theorem roundCylinderLength_pos_of_angularCos_lt_one (t : Iio (0 : ℝ)) (o x : RoundCylinder)
    (h : angularCos o.1 x.1 < 1) : 0 < roundCylinderLength t x o := by
  have hθ : 0 < sphereAngle o.1 x.1 := arccos_pos.mpr h
  have hsq := roundCylinderLength_sq t o x
  rw [roundCylinderLength_symm t o x] at hsq
  have hpos := mul_pos (sliceRadius_pos t) hθ
  by_contra! hn
  have hz : roundCylinderLength t x o = 0 := le_antisymm hn ENNReal.toReal_nonneg
  rw [hz,zero_pow (by norm_num : 2 ≠ 0)] at hsq
  nlinarith only [hsq,sq_pos_of_pos hpos,sq_nonneg (o.2-x.2)]

theorem angularSin_pos_of_cos {o x : RoundLink} (hl : -1 < angularCos o x)
    (hr : angularCos o x < 1) : 0 < angularSin o x := by
  exact Real.sqrt_pos.mpr (by nlinarith only [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hl)])

theorem terminalDirection_unit (t : Iio (0 : ℝ)) (o x : RoundCylinder)
    (hl : -1 < angularCos o.1 x.1) (hr : angularCos o.1 x.1 < 1) :
    ‖terminalDirection t o x‖ = 1 := by
  let R := sliceRadius t
  let γ := sphereAngle o.1 x.1
  let k := R*γ/angularSin o.1 x.1
  let z := x.2-o.2
  have hs := angularSin_pos_of_cos hl hr
  have hs₂ : angularSin o.1 x.1 ^ 2 = 1 - angularCos o.1 x.1 ^ 2 :=
    Real.sq_sqrt ((sq_nonneg (terminalTangential o.1 x.1 |> norm)).trans_eq
      (norm_terminalTangential_sq o.1 x.1))
  have hh : ⟪terminalTangential o.1 x.1,(o.1 : Euc 4)⟫ = 0 :=
    (real_inner_comm _ _).trans (inner_terminalTangential _ _)
  have h₁ : ‖k • terminalTangential o.1 x.1 + z • (o.1 : Euc 4)‖ ^ 2 =
      (R*γ)^2 + z^2 := by
    rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,hh,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_of_mem_sphere,mul_one,mul_pow,sq_abs,sq_abs,
      norm_terminalTangential_sq,← hs₂]
    dsimp only [k]
    field_simp [hs.ne']
    ring
  have hlen : roundCylinderLength t x o ^ 2 = (R*γ)^2 + z^2 := by
    rw [roundCylinderLength_symm,roundCylinderLength_sq]
    dsimp only [R,γ,z]
    ring
  have hn := (sq_eq_sq₀ (norm_nonneg _) ENNReal.toReal_nonneg).mp (h₁.trans hlen.symm)
  have hd := roundCylinderLength_pos_of_angularCos_lt_one t o x hr
  change ‖(roundCylinderLength t x o)⁻¹ • (k • _ + z • (o.1 : Euc 4))‖ = 1
  rw [norm_smul,hn,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd)]
  exact inv_mul_cancel₀ hd.ne'

theorem terminalDirection_reflection (t : Iio (0 : ℝ)) (o x : RoundCylinder) :
    terminalDirection t o ((roundSymmetry o).map x) = -terminalDirection t o x := by
  let S := roundSymmetry o
  have ha : angularCos o.1 (S.map x).1 = angularCos o.1 x.1 := by
    dsimp only [angularCos,RoundMotion.map]
    rw [show S = roundSymmetry o from rfl,roundSymmetry_angular_val,inner_sub_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    ring
  have hp : terminalTangential o.1 (S.map x).1 = -terminalTangential o.1 x.1 := by
    change ((S.map x).1 : Euc 4) - angularCos o.1 (S.map x).1 • (o.1 : Euc 4) = _
    rw [ha,show ((S.map x).1 : Euc 4) = ((roundSymmetry o).angular x.1 : Euc 4) from rfl,
      roundSymmetry_angular_val]
    dsimp only [angularCos,terminalTangential]
    module
  have hd : roundCylinderLength t (S.map x) o = roundCylinderLength t x o := by
    calc
      _ = roundCylinderLength t (S.map x) (S.map o) := by rw [roundSymmetry_fixes]
      _ = _ := S.length_map t x o
  change terminalDirection t o (S.map x) = _
  simp only [terminalDirection,hd,hp,angularSin,ha,
    show sphereAngle o.1 (S.map x).1 = sphereAngle o.1 x.1 from congrArg arccos ha]
  change _ • (_ • -_ + ((-1*x.2+2*o.2)-o.2) • _) = -(_ • (_ • _ + _ • _))
  rw [show -1*x.2+2*o.2-o.2 = -(x.2-o.2) by ring,neg_smul,smul_neg,← neg_add,smul_neg]

end BryantBlueprint.SphericalEnd
