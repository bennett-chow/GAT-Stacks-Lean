/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.PolarLocalIsometry
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype
import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Metric
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! # Coordinate fields and intrinsic directional derivatives in the regular polar chart -/

noncomputable section

open Bundle Manifold Set TopologicalSpace
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Schwarzschild.Polar

def axis (i : Fin 5) : Coordinates := EuclideanSpace.single i 1

@[simp] theorem axis_apply (i j : Fin 5) : axis i j = if i = j then 1 else 0 := by
  simp [axis,eq_comm]

private def constantSection (i : Fin 5) :
    ContMDiffSection 𝓘(ℝ,Coordinates) Coordinates ∞
      (TangentSpace 𝓘(ℝ,Coordinates) : Coordinates → Type _) :=
  ⟨fun _ => axis i,contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const⟩

def field (m : ℝ) (i : Fin 5) : (w : regular m) → TangentSpace 𝓘(ℝ,Coordinates) w :=
  restrictOpenTangentField (I := 𝓘(ℝ,Coordinates)) (regular m) (constantSection i)

@[simp] theorem field_apply (m : ℝ) (i : Fin 5) (w : regular m) : field m i w = axis i :=
  restrictOpenTangentField_apply (I := 𝓘(ℝ,Coordinates)) (regular m) (constantSection i) w

theorem contMDiff_field (m : ℝ) (i : Fin 5) :
    ContMDiff 𝓘(ℝ,Coordinates) (𝓘(ℝ,Coordinates).prod 𝓘(ℝ,Coordinates)) ∞ (T% (field m i)) :=
  contMDiff_restrictOpen_section (regular m) (constantSection i)

theorem bracket_field (m : ℝ) (i j : Fin 5) (w : regular m) :
    VectorField.mlieBracket 𝓘(ℝ,Coordinates) (field m i) (field m j) w = 0 := by
  rw [field,field,← mlieBracket_restrictOpen,restrictOpenTangentField_apply,
    ← VectorField.mlieBracketWithin_univ,VectorField.mlieBracketWithin_eq_lieBracketWithin]
  change VectorField.lieBracketWithin ℝ (fun _ : Coordinates => axis i) (fun _ => axis j)
    univ _ = (0 : Coordinates)
  simp [VectorField.lieBracketWithin]

def liftField (f : Field) (w : Coordinates) := f (w 0) (w 2)

theorem mvfderiv_liftField {m : ℝ} (f : Field) (w : regular m)
    (hf : DifferentiableAt ℝ (liftField f) w.val) (j : Fin 5) :
    mvfderiv (I := 𝓘(ℝ,Coordinates)) (fun z : regular m => liftField f z.val) w (axis j) =
      coordDeriv j f (w.val 0) (w.val 2) := by
  erw [mvfderiv_restrictOpen (I := 𝓘(ℝ,Coordinates)) (regular m) (liftField f) w (axis j)
    hf.mdifferentiableAt,mvfderiv_model_apply_eq_fderiv,← hf.lineDeriv_eq_fderiv]
  unfold lineDeriv liftField coordDeriv
  by_cases hj : j = 0
  · subst j
    simp only [ite_true]
    change deriv (fun t : ℝ => f (w.val 0 + t * axis 0 0) (w.val 2 + t * axis 0 2)) 0 = _
    simp only [axis_apply,ite_true,ite_false,mul_one,mul_zero,add_zero,
      show (0 : Fin 5) ≠ 2 by decide]
    simpa only [add_zero] using deriv_comp_const_add (fun s => f s (w.val 2)) (w.val 0) 0
  by_cases hk : j = 2
  · subst j
    change deriv (fun t : ℝ => f (w.val 0 + t * axis 2 0) (w.val 2 + t * axis 2 2)) 0 = _
    simp [deriv_comp_const_add]
  change deriv (fun t : ℝ => f (w.val 0 + t * axis j 0) (w.val 2 + t * axis j 2)) 0 = _
  simp [hj,hk]

theorem contDiffOn_lift_diag {m : ℝ} (hm : 0 < m) (i : Fin 5) :
    ContDiffOn ℝ ∞ (liftField (diag m i)) (regular m) := by
  have h₁ (w : Coordinates) (hw : w ∈ regular m) : w 0 - m ≠ 0 := (sub_pos.mpr hw.1).ne'
  have h₂ (w : Coordinates) (hw : w ∈ regular m) : w 0 ≠ 0 := (hm.trans hw.1).ne'
  have h₃ (w : Coordinates) (hw : w ∈ regular m) : 1 - w 2 ^ 2 ≠ 0 := hw.2.ne'
  have hR : ContDiffOn ℝ ∞ (coordinate 0) (regular m) := (coordinate 0).contDiff.contDiffOn
  have hZ : ContDiffOn ℝ ∞ (coordinate 2) (regular m) := (coordinate 2).contDiff.contDiffOn
  fin_cases i
  · exact hR.div (hR.sub contDiffOn_const) h₁
  · exact (hR.sub contDiffOn_const).div hR h₂
  · exact (hR.pow 2).div (contDiffOn_const.sub (hZ.pow 2)) h₃
  · exact (hR.pow 2).mul (contDiffOn_const.sub (hZ.pow 2))
  · exact contDiffOn_const

end DifferentialGeometry.Schwarzschild.Polar
