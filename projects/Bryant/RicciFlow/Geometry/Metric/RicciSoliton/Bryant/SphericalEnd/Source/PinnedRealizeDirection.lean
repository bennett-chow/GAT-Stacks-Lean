/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PinnedTerminalDirection
import DifferentialGeometry.Geometry.Metric.Sphere.Round.GreatCircle

/-! # Realizing short terminal endpoint directions in the native round model -/
noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry Real
open scoped Topology RealInnerProductSpace
namespace BryantBlueprint.SphericalEnd
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3+1) := ⟨by simp⟩

/-- A great-circle displacement of angular length alpha and an axial
displacement b have an explicit direction and exact product length. -/
theorem direction_of_great_circle (t : Iio (0 : ℝ)) (o : RoundCylinder)
    (v : Euc 4) (hv : ‖v‖ = 1) (ho : ⟪(o.1 : Euc 4), v⟫ = 0) {α : ℝ} (hα : 0 < α)
    (hπ : α < π / 2) (b : ℝ) :
    let x : RoundCylinder := (greatCircle o.1 v hv ho α,o.2+b)
    angularCos o.1 x.1 = cos α ∧ sphereAngle o.1 x.1 = α ∧
      roundCylinderLength t x o ^ 2 = (sliceRadius t*α)^2+b^2 ∧
      terminalDirection t o x =
        (roundCylinderLength t x o)⁻¹ • ((sliceRadius t*α) • v + b • (o.1 : Euc 4)) := by
  intro x
  have hcx : angularCos o.1 x.1 = cos α := by
    simp [x,angularCos,greatCircle_val,inner_add_right,real_inner_smul_right,ho,
      norm_eq_of_mem_sphere]
  have hp : α < π := hπ.trans (by linarith [pi_pos])
  have hθ : sphereAngle o.1 x.1 = α := (congrArg arccos hcx).trans (arccos_cos hα.le hp.le)
  have hlen : roundCylinderLength t x o ^ 2 = (sliceRadius t*α)^2+b^2 := by
    rw [roundCylinderLength_symm,roundCylinderLength_sq,hθ]
    dsimp only [x]
    ring
  have hσ : angularSin o.1 x.1 = sin α := by
    rw [angularSin,hcx,← sin_eq_sqrt_one_sub_cos_sq hα.le hp.le]
  have htan : terminalTangential o.1 x.1 = sin α • v := by
    change (x.1 : Euc 4) - angularCos o.1 x.1 • (o.1 : Euc 4) = _
    rw [hcx]
    change cos α • (o.1 : Euc 4) + sin α • v - cos α • (o.1 : Euc 4) = _
    abel
  refine ⟨hcx,hθ,hlen,?_⟩
  rw [terminalDirection,htan,hθ,hσ,smul_smul,div_mul_cancel₀ _ (sin_pos_of_pos_of_lt_pi hα hp).ne']
  dsimp only [x]
  rw [add_sub_cancel_left]

/-- Every nonaxial Euclidean unit direction is represented by arbitrarily
short *actual* cylinder segments with both endpoints away from the angular poles. -/
theorem exists_short_endpoint_of_direction (t : Iio (0 : ℝ)) (o : RoundCylinder) (w : RoundLink)
    (hw : terminalTangential o.1 w ≠ 0) {D : ℝ} (hD : 0 < D) :
    ∃ x : RoundCylinder, 0 < angularCos o.1 x.1 ∧ angularCos o.1 x.1 < 1 ∧
      2*roundCylinderLength t x o < D ∧ terminalDirection t o x = (w : Euc 4) := by
  let v := terminalTangential o.1 w
  let n := ‖v‖
  let R := sliceRadius t
  let a := angularCos o.1 w
  have hn : 0 < n := norm_pos_iff.mpr hw
  have hR : 0 < R := sliceRadius_pos _
  obtain ⟨κ,hκ,hκb⟩ := exists_between (lt_min (show 0 < D/2 by positivity)
    (show 0 < R*(π/2)/n by positivity))
  have hα : 0 < κ*n/R := by positivity
  have hp : κ*n/R < π/2 := (div_lt_iff₀ hR).mpr (by
    have h := (lt_div_iff₀ hn).mp (lt_min_iff.mp hκb).2
    linarith only [h])
  let v₁ := NormedSpace.normalize v
  have hv : ‖v₁‖ = 1 := NormedSpace.norm_normalize hw
  have ho : ⟪(o.1 : Euc 4),v₁⟫ = 0 := by
    dsimp only [v₁,NormedSpace.normalize]
    rw [real_inner_smul_right,inner_terminalTangential,mul_zero]
  let x : RoundCylinder := (greatCircle o.1 v₁ hv ho (κ*n/R),o.2+κ*a)
  obtain ⟨hc,_,hL,hd⟩ := direction_of_great_circle t o v₁ hv ho hα hp (κ*a)
  have he : R*(κ*n/R) = κ*n := mul_div_cancel₀ _ hR.ne' |>.symm.symm
  have hn₂ : n^2+a^2 = 1 := by
    dsimp only [n,v,a]
    linarith only [norm_terminalTangential_sq o.1 w]
  have hdist : roundCylinderLength t x o = κ := by
    apply (sq_eq_sq₀ (show 0 ≤ roundCylinderLength t x o from ENNReal.toReal_nonneg) hκ.le).mp
    change roundCylinderLength t x o ^ 2 = (R*(κ*n/R))^2+(κ*a)^2 at hL
    rw [hL,he]
    nlinarith only [congrArg (fun z : ℝ => κ^2*z) hn₂]
  refine ⟨x,hc ▸ cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hp⟩,
    hc ▸ (by simpa using cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hp.le hα),?_,?_⟩
  · rw [hdist]
    linarith only [(lt_min_iff.mp hκb).1]
  · change terminalDirection t o x = (roundCylinderLength t x o)⁻¹ •
      ((R*(κ*n/R)) • v₁ + (κ*a) • (o.1 : Euc 4)) at hd
    rw [hd,hdist,he,← smul_smul,show n • v₁ = v from NormedSpace.norm_smul_normalize _,
      ← smul_smul,← smul_add,smul_smul,inv_mul_cancel₀ hκ.ne',one_smul]
    exact sub_add_cancel _ _

end BryantBlueprint.SphericalEnd
