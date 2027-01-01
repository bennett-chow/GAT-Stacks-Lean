import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual radial homotopy equivalence for the open exterior and punctured real normed space.
No finite dimension, nonempty base or strong deformation retract is assumed. -/

noncomputable section
open unitInterval

namespace IndexTheory.SpinCIndex.PuncturedExteriorHomotopy

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Punctured := {x : E // x ≠ 0}
abbrev Exterior (R : ℝ) := {x : E // R < ‖x‖}

variable {E}

/-- The actual open-exterior inclusion into the punctured vector space. -/
def inclusion (R : ℝ) (hR : 0 ≤ R) : C(Exterior E R, Punctured E) :=
  ⟨fun x => ⟨x, norm_pos_iff.mp (lt_of_le_of_lt hR x.property)⟩, by fun_prop⟩

/-- Push points radially outward by t*R, retaining their direction. -/
def radial (R : ℝ) (t : I) (x : Punctured E) : E :=
  (1 + (t : ℝ) * R / ‖(x : E)‖) • (x : E)

theorem radial_norm (R : ℝ) (hR : 0 ≤ R) (t : I) (x : Punctured E) :
    ‖radial R t x‖ = ‖(x : E)‖ + (t : ℝ) * R := by
  have hx : 0 < ‖(x : E)‖ := norm_pos_iff.mpr x.property
  have ht : 0 ≤ (t : ℝ) := t.property.1
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

theorem radial_ne_zero (R : ℝ) (hR : 0 ≤ R) (t : I) (x : Punctured E) :
    radial R t x ≠ 0 := by
  apply norm_pos_iff.mp
  rw [radial_norm R hR]
  exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr x.property)
    (mul_nonneg t.property.1 hR)

theorem radial_continuous (R : ℝ) :
    Continuous (fun p : I × Punctured E => radial R p.1 p.2) := by
  have hx : Continuous (fun p : I × Punctured E => (p.2 : E)) :=
    continuous_subtype_val.comp continuous_snd
  exact (continuous_const.add
    (((continuous_subtype_val.comp continuous_fst).mul continuous_const).div hx.norm
      (fun p => norm_ne_zero_iff.mpr p.2.property))).smul hx

theorem radial_one_exterior (R : ℝ) (hR : 0 ≤ R) (x : Punctured E) :
    R < ‖radial R 1 x‖ := by
  rw [radial_norm R hR]
  simpa only [Set.Icc.coe_one, one_mul, lt_add_iff_pos_left] using
    (norm_pos_iff.mpr x.property)

/-- At t=1 the point is strictly outside radius R, even for R=0. -/
def push (R : ℝ) (hR : 0 ≤ R) : C(Punctured E, Exterior E R) where
  toFun x := ⟨radial R 1 x, radial_one_exterior R hR x⟩
  continuous_toFun :=
    ((radial_continuous R).comp (continuous_const.prodMk continuous_id)).subtype_mk _

/-- The radial homotopy stays in the punctured space. -/
def puncturedHomotopy (R : ℝ) (hR : 0 ≤ R) :
    ContinuousMap.Homotopy (ContinuousMap.id (Punctured E))
      ((inclusion R hR).comp (push R hR)) where
  toFun p := ⟨radial R p.1 p.2, radial_ne_zero R hR p.1 p.2⟩
  continuous_toFun := (radial_continuous R).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    simp [radial]
  map_one_left _ := rfl

theorem radial_exterior (R : ℝ) (hR : 0 ≤ R) (t : I) (x : Exterior E R) :
    R < ‖radial R t (inclusion R hR x)‖ := by
  rw [radial_norm R hR]
  exact lt_of_lt_of_le x.property
    (le_add_of_nonneg_right (mul_nonneg t.property.1 hR))

/-- The same radial homotopy stays outside radius R when it starts there.
It does not fix the exterior pointwise, so no deformation-retract claim is made. -/
def exteriorHomotopy (R : ℝ) (hR : 0 ≤ R) :
    ContinuousMap.Homotopy (ContinuousMap.id (Exterior E R))
      ((push R hR).comp (inclusion R hR)) where
  toFun p := ⟨radial R p.1 (inclusion R hR p.2), radial_exterior R hR p.1 p.2⟩
  continuous_toFun := ((radial_continuous R).comp
    (continuous_fst.prodMk ((inclusion R hR).continuous.comp continuous_snd))).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    simp [radial, inclusion]
  map_one_left _ := rfl

/-- The actual inclusion of an open exterior is a homotopy equivalence. -/
def exteriorEquivPunctured (R : ℝ) (hR : 0 ≤ R) :
    ContinuousMap.HomotopyEquiv (Exterior E R) (Punctured E) where
  toFun := inclusion R hR
  invFun := push R hR
  left_inv := ⟨(exteriorHomotopy R hR).symm⟩
  right_inv := ⟨(puncturedHomotopy R hR).symm⟩

theorem exteriorEquivPunctured_forward (R : ℝ) (hR : 0 ≤ R) :
    (exteriorEquivPunctured (E := E) R hR).toFun = inclusion R hR := rfl

end IndexTheory.SpinCIndex.PuncturedExteriorHomotopy
