/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.ScalarDerivative

/-! # Derivatives of the rotating orthonormal frame on the two-sphere -/

noncomputable section

open scoped ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild.Polar

def lat (w : Coordinates) := latitudeFactor (w 2)
def hor (a : Fin 3) (w : Coordinates) := horizontal (w 3) a
def az (a : Fin 3) (w : Coordinates) := azimuth (w 3) a
def sph (a : Fin 3) (w : Coordinates) := spherical (w 2) (w 3) a
def mer (a : Fin 3) (w : Coordinates) := meridian (w 2) (w 3) a

theorem lat_sq {m : ℝ} (w : regular m) : lat w.val ^ 2 = 1 - (w.val 2)^2 :=
  Real.sq_sqrt w.property.2.le

theorem lat_pos {m : ℝ} (w : regular m) : 0 < lat w.val := latitudeFactor_pos w.property.2

theorem sph_eq (a : Fin 3) (w : Coordinates) :
    sph a w = lat w * hor a w + w 2 * north a := rfl

theorem mer_eq (a : Fin 3) (w : Coordinates) :
    mer a w = -(w 2) * hor a w + lat w * north a := rfl

private theorem hasDerivAt_azimuth (φ : ℝ) : HasDerivAt azimuth (-horizontal φ) φ := by
  have h := ((Real.hasDerivAt_sin φ).neg.smul_const (EuclideanSpace.single (0 : Fin 3) (1:ℝ))).add
    ((Real.hasDerivAt_cos φ).smul_const (EuclideanSpace.single (1 : Fin 3) (1:ℝ)))
  convert h using 1
  · rfl
  · change -(Real.cos φ • EuclideanSpace.single (0 : Fin 3) (1:ℝ) +
      Real.sin φ • EuclideanSpace.single 1 1) = _
    simp [neg_smul,add_comm]

theorem derivative_lat {m : ℝ} (w : regular m) (v : Coordinates) :
    HasDirectionalDerivative lat w.val v (-w.val 2 / lat w.val * v 2) :=
  (HasDirectionalDerivative.coordinate_eval 2).comp (hasDerivAt_latitudeFactor w.property.2)

theorem derivative_hor (a : Fin 3) (w v : Coordinates) :
    HasDirectionalDerivative (hor a) w v (az a w * v 3) := by
  let L : E3 →L[ℝ] ℝ := EuclideanSpace.proj a
  exact (HasDirectionalDerivative.coordinate_eval 3 (w := w) (v := v)).comp
    (L.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_horizontal _))

theorem derivative_az (a : Fin 3) (w v : Coordinates) :
    HasDirectionalDerivative (az a) w v (-hor a w * v 3) := by
  let L : E3 →L[ℝ] ℝ := EuclideanSpace.proj a
  exact (HasDirectionalDerivative.coordinate_eval 3 (w := w) (v := v)).comp
    (L.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_azimuth _))

theorem derivative_sph {m : ℝ} (a : Fin 3) (w : regular m) (v : Coordinates) :
    HasDirectionalDerivative (sph a) w.val v
      (v 2 / lat w.val * mer a w.val + lat w.val * v 3 * az a w.val) := by
  have h := ((derivative_lat w v).mul (derivative_hor a w.val v)).add
    ((HasDirectionalDerivative.coordinate_eval 2 (w := w.val) (v := v)).mul
      (HasDirectionalDerivative.const (north a)))
  apply h.congr
  rw [mer_eq]
  change -w.val 2 / lat w.val * v 2 * hor a w.val + lat w.val * (az a w.val * v 3) +
    (v 2 * north a + w.val 2 * 0) = _
  field_simp [(lat_pos w).ne']
  ring

theorem derivative_mer {m : ℝ} (a : Fin 3) (w : regular m) (v : Coordinates) :
    HasDirectionalDerivative (mer a) w.val v
      (-(v 2 / lat w.val) * sph a w.val - w.val 2 * v 3 * az a w.val) := by
  have negZ := (HasDirectionalDerivative.const (w := w.val) (v := v) (0:ℝ)).sub
    (HasDirectionalDerivative.coordinate_eval 2)
  have h := (negZ.mul (derivative_hor a w.val v)).add
    ((derivative_lat w v).mul (HasDirectionalDerivative.const (north a)))
  simp only [zero_sub] at h
  apply h.congr
  rw [sph_eq]
  change -v 2 * hor a w.val + -w.val 2 * (az a w.val * v 3) +
    (-w.val 2 / lat w.val * v 2 * north a + lat w.val * 0) = _
  field_simp [(lat_pos w).ne']
  ring

theorem neg_hor_eq {m : ℝ} (a : Fin 3) (w : regular m) :
    -hor a w.val = -lat w.val * sph a w.val + w.val 2 * mer a w.val := by
  rw [sph_eq,mer_eq]
  linear_combination (hor a w.val) * (lat_sq w)

private theorem hor_val (φ : ℝ) :
    horizontal φ = WithLp.toLp 2 ![Real.cos φ, Real.sin φ, 0] := by
  change Real.cos φ • EuclideanSpace.single (0 : Fin 3) (1:ℝ) +
    Real.sin φ • EuclideanSpace.single (1 : Fin 3) (1:ℝ) = _
  ext i
  fin_cases i <;> simp

private theorem az_val (φ : ℝ) :
    azimuth φ = WithLp.toLp 2 ![-Real.sin φ, Real.cos φ, 0] := by
  change -Real.sin φ • EuclideanSpace.single (0 : Fin 3) (1:ℝ) +
    Real.cos φ • EuclideanSpace.single (1 : Fin 3) (1:ℝ) = _
  ext i
  fin_cases i <;> simp

private theorem north_val : north = WithLp.toLp 2 ![(0:ℝ),0,1] := by
  change (0:ℝ) • EuclideanSpace.single (0 : Fin 3) (1:ℝ) + 0 • EuclideanSpace.single 1 1 +
    1 • EuclideanSpace.single 2 1 = _
  ext i
  fin_cases i <;> simp

theorem frame_components {m : ℝ} (w : regular m) (a b : Fin 3) :
    sph a w.val * sph b w.val + mer a w.val * mer b w.val + az a w.val * az b w.val =
      if a = b then 1 else 0 := by
  rw [sph_eq,sph_eq,mer_eq,mer_eq]
  have h₁ := lat_sq w
  calc
    _ = ((lat w.val)^2 + (w.val 2)^2) * (hor a w.val * hor b w.val + north a * north b) +
          az a w.val * az b w.val := by ring
    _ = _ := by
      rw [show (lat w.val)^2 + (w.val 2)^2 = 1 by linarith,one_mul]
      fin_cases a <;> fin_cases b <;>
        simp [hor,az,hor_val,az_val,north_val] <;> nlinarith [Real.sin_sq_add_cos_sq (w.val 3)]

end DifferentialGeometry.Schwarzschild.Polar
