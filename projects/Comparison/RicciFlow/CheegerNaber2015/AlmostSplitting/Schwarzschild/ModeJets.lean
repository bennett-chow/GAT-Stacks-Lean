/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.AngularDerivatives

/-! # Computed first and second jets of the Schwarzschild harmonic coordinates -/

noncomputable section

open Manifold Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Schwarzschild.Polar

def mode (m c : ℝ) (a : Fin 3) (w : Coordinates) :=
  amplitude m (w 0) * sph a w + c * (w 4 * w 4 - primitive m (w 0) - 1/2)

def firstFormula (m c r t L A B C : ℝ) (j : Fin 5) :=
  ![A - c * primitiveSlope m r,0,amplitude m r * B / L,
    amplitude m r * L * C,2*c*t] j

def first (m c : ℝ) (a : Fin 3) (j : Fin 5) (w : Coordinates) :=
  firstFormula m c (w 0) (w 4) (lat w) (sph a w) (mer a w) (az a w) j

def secondFormula (m c r z L A B C : ℝ) (v : Coordinates) (j : Fin 5) :=
  let h := amplitude m r
  let dA := v 2 / L * B + L * v 3 * C
  let dB := -(v 2 / L) * A - z * v 3 * C
  let dC := (-L*A + z*B) * v 3
  let dL := -z/L * v 2
  ![dA - c * ((2/3 * (1 - m^2/r^2)) * v 0), 0,
    ((v 0 * B + h*dB)*L - h*B*dL)/L^2,
    (v 0*L + h*dL)*C + h*L*dC,2*c*v 4] j

private theorem derivative_amplitude (m : ℝ) (w v : Coordinates) :
    HasDirectionalDerivative (fun x : Coordinates => amplitude m (x 0)) w v (v 0) := by
  apply ((HasDirectionalDerivative.coordinate_eval (w := w) (v := v) 0).sub
    (HasDirectionalDerivative.const (m/2))).congr
  simp

private theorem derivative_primitive {m : ℝ} (hm : 0 < m) (w : regular m) (v : Coordinates) :
    HasDirectionalDerivative (fun x : Coordinates => primitive m (x 0)) w.val v
      (primitiveSlope m (w.val 0) * v 0) :=
  (HasDirectionalDerivative.coordinate_eval 0 (w := w.val) (v := v)).comp
    (hasDerivAt_primitive hm (hm.trans w.property.1))

private theorem derivative_slope {m : ℝ} (hm : 0 < m) (w : regular m) (v : Coordinates) :
    HasDirectionalDerivative (fun x : Coordinates => primitiveSlope m (x 0)) w.val v
      ((2/3 * (1 - m^2/(w.val 0)^2)) * v 0) :=
  (HasDirectionalDerivative.coordinate_eval 0 (w := w.val) (v := v)).comp
    (hasDerivAt_primitiveSlope (hm.trans w.property.1))

theorem partial_mode {m : ℝ} (hm : 0 < m) (c : ℝ) (a : Fin 3) (i : Fin 5) (w : regular m) :
    partialField (fun y : regular m => mode m c a y.val) i w = first m c a i w.val := by
  let v := axis i
  have ht := HasDirectionalDerivative.coordinate_eval 4 (w := w.val) (v := v)
  have h := ((derivative_amplitude m w.val v).mul (derivative_sph a w v)).add
    ((HasDirectionalDerivative.const c).mul (((ht.mul ht).sub (derivative_primitive hm w v)).sub
      (HasDirectionalDerivative.const (1/2))))
  apply (h.congr ?_).partialField_eq
  fin_cases i <;> simp [v,first,firstFormula,coordinate,axis_apply] <;> ring

theorem partial_first {m : ℝ} (hm : 0 < m) (c : ℝ) (a : Fin 3) (i j : Fin 5) (w : regular m) :
    partialField (fun y : regular m => first m c a j y.val) i w =
      secondFormula m c (w.val 0) (w.val 2) (lat w.val) (sph a w.val)
        (mer a w.val) (az a w.val) (axis i) j := by
  let v := axis i
  have hs := derivative_sph a w v
  have hb := derivative_mer a w v
  have hc := (derivative_az a w.val v).congr (by rw [neg_hor_eq a w])
  have hl := derivative_lat w v
  have hh := derivative_amplitude m w.val v
  have hd := derivative_slope hm w v
  have ht := HasDirectionalDerivative.coordinate_eval 4 (w := w.val) (v := v)
  fin_cases j
  · apply ((hs.sub ((HasDirectionalDerivative.const c).mul hd)).congr ?_).partialField_eq
    simp [secondFormula,v]
  · exact (HasDirectionalDerivative.const 0).partialField_eq
  · exact ((hh.mul hb).div hl (lat_pos w).ne').partialField_eq
  · exact ((hh.mul hl).mul hc).partialField_eq
  · apply (((HasDirectionalDerivative.const (2*c)).mul ht).congr ?_).partialField_eq
    simp [secondFormula,v]

theorem contDiffOn_mode {m : ℝ} (hm : 0 < m) (c : ℝ) (a : Fin 3) :
    ContDiffOn ℝ ∞ (mode m c a) (regular m) := by
  have hr : ContDiffOn ℝ ∞ (coordinate 0) (regular m) := (coordinate 0).contDiff.contDiffOn
  have ht : ContDiffOn ℝ ∞ (coordinate 4) (regular m) := (coordinate 4).contDiff.contDiffOn
  have hs : ContDiffOn ℝ ∞ (sph a) (regular m) :=
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (contDiffOn_directionMap m)
  have hlog := (hr.div_const m).log (fun x hx => (div_pos (hm.trans hx.1) hm).ne')
  unfold mode amplitude primitive
  change ContDiffOn ℝ ∞ (fun w : Coordinates => (coordinate 0 w - m/2) * sph a w +
    c * (coordinate 4 w * coordinate 4 w - (((coordinate 0 w)^2-m^2)/3 +
    2*m*(coordinate 0 w-m)/3 + 2*m^2/3 * Real.log (coordinate 0 w/m)) - 1/2)) _
  fun_prop

def smoothMode {m : ℝ} (hm : 0 < m) (c : ℝ) (a : Fin 3) :
    C^∞⟮𝓘(ℝ, Coordinates), regular m; ℝ⟯ :=
  ⟨fun w => mode m c a w.val,(contDiffOn_mode hm c a).contMDiffOn.comp_contMDiff
    (contMDiff_subtype_val (U := regular m)) (fun w => w.property)⟩

end DifferentialGeometry.Schwarzschild.Polar
