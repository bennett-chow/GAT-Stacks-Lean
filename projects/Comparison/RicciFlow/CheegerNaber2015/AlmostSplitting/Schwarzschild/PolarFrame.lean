/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Schwarzschild.CartesianTuple
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Unit angular frames in the two Euclidean factors of the global chart -/

noncomputable section

open scoped ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Schwarzschild.Polar

private def e₂ (i : Fin 2) : E2 := EuclideanSpace.single i (1 : ℝ)
private def e₃ (i : Fin 3) : E3 := EuclideanSpace.single i (1 : ℝ)

def pair (a b : ℝ) : E2 := a • e₂ 0 + b • e₂ 1
def triple (a b c : ℝ) : E3 := a • e₃ 0 + b • e₃ 1 + c • e₃ 2

theorem inner_pair (a b c d : ℝ) : ⟪pair a b,pair c d⟫ = a * c + b * d := by
  simp [pair,e₂,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    EuclideanSpace.inner_single_left, mul_comm]

theorem inner_triple (a b c d e f : ℝ) :
    ⟪triple a b c,triple d e f⟫ = a * d + b * e + c * f := by
  simp [triple,e₃,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    EuclideanSpace.inner_single_left, mul_comm]

def circle (θ : ℝ) := pair (Real.cos θ) (Real.sin θ)
def circleTangent (θ : ℝ) := pair (-Real.sin θ) (Real.cos θ)

theorem circle_frame (θ : ℝ) : ⟪circle θ,circle θ⟫ = 1 ∧ ⟪circle θ,circleTangent θ⟫ = 0 ∧
    ⟪circleTangent θ,circleTangent θ⟫ = 1 := by
  simp only [circle,circleTangent,inner_pair]
  constructor <;> [skip; constructor] <;> nlinarith [Real.sin_sq_add_cos_sq θ]

theorem hasDerivAt_circle (θ : ℝ) : HasDerivAt circle (circleTangent θ) θ :=
  ((Real.hasDerivAt_cos θ).smul_const (e₂ 0)).add ((Real.hasDerivAt_sin θ).smul_const (e₂ 1))

def horizontal (φ : ℝ) := Real.cos φ • e₃ 0 + Real.sin φ • e₃ 1
def azimuth (φ : ℝ) := (-Real.sin φ) • e₃ 0 + Real.cos φ • e₃ 1
def north : E3 := triple 0 0 1

theorem horizontal_frame (φ : ℝ) :
    ⟪horizontal φ,horizontal φ⟫ = 1 ∧ ⟪horizontal φ,azimuth φ⟫ = 0 ∧
      ⟪horizontal φ,north⟫ = 0 ∧ ⟪azimuth φ,azimuth φ⟫ = 1 ∧
      ⟪azimuth φ,north⟫ = 0 ∧ ⟪north,north⟫ = 1 := by
  rw [show horizontal φ = triple (Real.cos φ) (Real.sin φ) 0 by simp [horizontal,triple],
    show azimuth φ = triple (-Real.sin φ) (Real.cos φ) 0 by simp [azimuth,triple]]
  simp only [north,inner_triple]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith [Real.sin_sq_add_cos_sq φ]

theorem hasDerivAt_horizontal (φ : ℝ) : HasDerivAt horizontal (azimuth φ) φ :=
  ((Real.hasDerivAt_cos φ).smul_const (e₃ 0)).add ((Real.hasDerivAt_sin φ).smul_const (e₃ 1))

def latitudeFactor (z : ℝ) := Real.sqrt (1 - z ^ 2)
def spherical (z φ : ℝ) := latitudeFactor z • horizontal φ + z • north
def meridian (z φ : ℝ) := (-z) • horizontal φ + latitudeFactor z • north

theorem latitudeFactor_pos {z : ℝ} (hz : 0 < 1 - z ^ 2) : 0 < latitudeFactor z :=
  Real.sqrt_pos.mpr hz

theorem spherical_frame {z : ℝ} (hz : 0 < 1 - z ^ 2) (φ : ℝ) :
    ⟪spherical z φ,spherical z φ⟫ = 1 ∧ ⟪spherical z φ,meridian z φ⟫ = 0 ∧
      ⟪spherical z φ,azimuth φ⟫ = 0 ∧ ⟪meridian z φ,meridian z φ⟫ = 1 ∧
      ⟪meridian z φ,azimuth φ⟫ = 0 ∧ ⟪azimuth φ,azimuth φ⟫ = 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := horizontal_frame φ
  have ha : latitudeFactor z ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hz.le
  have h₃' := (real_inner_comm (horizontal φ) north).trans h₃
  have h₅' := (real_inner_comm (azimuth φ) north).trans h₅
  simp only [spherical,meridian,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,h₁,h₂,h₃,h₄,h₆,h₃',h₅']
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> first | trivial | nlinarith

theorem hasDerivAt_latitudeFactor {z : ℝ} (hz : 0 < 1 - z ^ 2) :
    HasDerivAt latitudeFactor (-z / latitudeFactor z) z := by
  have h := (((hasDerivAt_id z).pow 2).const_sub 1).sqrt hz.ne'
  convert h using 1
  · rfl
  · dsimp [latitudeFactor]; ring

theorem contDiff_circle : ContDiff ℝ ∞ circle := by unfold circle pair; fun_prop
theorem contDiff_horizontal : ContDiff ℝ ∞ horizontal := by unfold horizontal; fun_prop

theorem circle_eq_coordinates (θ : ℝ) :
    circle θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  ext i
  fin_cases i <;> simp [circle,pair,e₂]

theorem spherical_eq_coordinates (z φ : ℝ) : spherical z φ =
    WithLp.toLp 2 ![latitudeFactor z * Real.cos φ, latitudeFactor z * Real.sin φ, z] := by
  ext i
  fin_cases i <;> simp [spherical,horizontal,north,triple,e₃]

end DifferentialGeometry.Schwarzschild.Polar
