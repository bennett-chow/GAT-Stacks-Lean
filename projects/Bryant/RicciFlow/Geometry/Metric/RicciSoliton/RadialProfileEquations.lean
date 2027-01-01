/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialOriginRicci
import RicciFlow.Geometry.Metric.RadialOriginHessian
import RicciFlow.Geometry.Metric.RicciSoliton.RadialOrigin

/-! # Radial profile equations and the actual steady soliton tensor -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator Set
open scoped Manifold ContDiff InnerProductSpace

namespace DifferentialGeometry.Geometry
open Riemannian

/-- Radial steady equation in squared radius, with denominators cleared. -/
def radialSteadyRadialResidual (A B : ℝ → ℝ) (s : ℝ) : ℝ :=
  A s * deriv B s + 2 * s * A s * deriv (deriv B) s -
    6 * deriv A s - 4 * s * deriv (deriv A) s

/-- Tangential steady equation in dimension three, with denominators cleared. -/
def radialSteadyTangentialResidual (A B : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 - A s ^ 2 - 10 * s * A s * deriv A s -
    4 * s ^ 2 * (deriv A s ^ 2 + A s * deriv (deriv A) s) +
    2 * s * A s ^ 2 * deriv B s + 4 * s ^ 2 * A s * deriv A s * deriv B s

theorem continuous_radialSteadyRadialResidual {A B : ℝ → ℝ}
    (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) :
    Continuous (radialSteadyRadialResidual A B) := by
  have ha0 := hA.continuous
  have ha1 := (hA.deriv' (n := 1)).continuous
  have ha2 := ((hA.deriv' (n := 1)).deriv' (n := 0)).continuous
  have hb1 := (hB.deriv' (n := 1)).continuous
  have hb2 := ((hB.deriv' (n := 1)).deriv' (n := 0)).continuous
  unfold radialSteadyRadialResidual
  fun_prop

private theorem radialSteadyTangentialResidual_eq
    {A : ℝ → ℝ} (h0 : A 0 = 1) (B : ℝ → ℝ) (s : ℝ) :
    radialSteadyTangentialResidual A B s = s *
      (radialOriginRadialRmCoeff A s + radialOriginQuotient (radialProfileSlope A) s +
        2 * A s * radialProfileSlope A s * deriv B s) := by
  have hC : radialProfileSlope A 0 = 1 := by simp [radialProfileSlope, h0]
  have hQ := mul_radialOriginQuotient hC s
  dsimp only [radialSteadyTangentialResidual, radialOriginRadialRmCoeff, radialProfileSlope] at *
  linear_combination -hQ

private theorem radialSteadyRadialResidual_eq
    {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (B : ℝ → ℝ) (s : ℝ) (hne : A s ≠ 0) :
    radialOriginRadialRmCoeff A s + radialOriginQuotient (radialProfileSlope A) s +
      2 * A s * radialProfileSlope A s * deriv B s + s *
        ((radialOriginMixedRmCoeff A s + radialOriginQuotient A s *
            radialOriginRadialRmCoeff A s) / A s ^ 2 +
          4 * deriv (deriv B) s + 2 * deriv B s * radialOriginConnectionCoeff A s) =
      2 * radialSteadyRadialResidual A B s / A s := by
  have hQ := mul_radialOriginQuotient h0 s
  have hJ := mul_radialOriginMixedRmCoeff hA h0 s
  have hH := mul_radialOriginConnectionCoeff h0 s
  dsimp only [radialOriginTangentialRmCoeff] at hJ
  have hZ : 2 * radialOriginRadialRmCoeff A s + A s ^ 2 *
      (2 * deriv B s + 4 * s * deriv (deriv B) s) =
      2 * A s * radialSteadyRadialResidual A B s := by
    simp only [radialOriginRadialRmCoeff, radialSteadyRadialResidual]
    ring
  field_simp
  linear_combination radialOriginRadialRmCoeff A s * hQ + hJ +
    2 * A s ^ 2 * deriv B s * hH + hZ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Away from the origin, the full actual soliton defect is determined by the
radial and tangential scalar residuals. No residual is assumed to vanish. -/
theorem radialOriginMetric_steady_defect
    (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (x u v : E) (hx : x ≠ 0) :
    let s := ‖x‖ ^ 2
    ricciTensor (radialOriginMetric A hA h0 hne) x u v +
      hessFun (radialOriginMetric A hA h0 hne) (fun y : E => B (‖y‖ ^ 2)) x u v =
      radialSteadyTangentialResidual A B s / s * ⟪u, v⟫_ℝ +
        (2 * s * radialSteadyRadialResidual A B s / A s -
          radialSteadyTangentialResidual A B s) / s ^ 2 * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ := by
  dsimp only
  rw [radialOriginMetric_ricci A hA h0 hne x u v,
    radialOriginMetric_hessFun A B hA hB h0 hne x u v]
  rw [hdim]
  norm_num only [Nat.cast_ofNat, sub_self, show (3 : ℝ) - 2 = 1 by norm_num, one_mul]
  have hn := hne (‖x‖ ^ 2) (sq_nonneg _)
  have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have ht := radialSteadyTangentialResidual_eq h0 B (‖x‖ ^ 2)
  have hr := radialSteadyRadialResidual_eq hA h0 B (‖x‖ ^ 2) hn
  dsimp only [radialOriginTangentialRmCoeff]
  have hk : A (‖x‖ ^ 2) ^ 2 * radialOriginQuotient (radialProfileSlope A) (‖x‖ ^ 2) /
      A (‖x‖ ^ 2) ^ 2 = radialOriginQuotient (radialProfileSlope A) (‖x‖ ^ 2) := by
    field_simp
  rw [hk]
  rw [ht]
  field_simp at hr ⊢
  linear_combination ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ * hr

/-- The punctured radial equation forces the correct origin compatibility. -/
theorem radialSteadyRadialResidual_origin_compatibility
    {A B : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (h0 : A 0 = 1)
    (heq : ∀ s : ℝ, 0 < s → radialSteadyRadialResidual A B s = 0) :
    deriv B 0 = 6 * deriv A 0 := by
  have hOn : EqOn (radialSteadyRadialResidual A B) (fun _ => 0) (Ioi 0) := heq
  have hc := hOn.closure (continuous_radialSteadyRadialResidual hA hB) continuous_const
  have hz : (0 : ℝ) ∈ closure (Ioi 0) := by
    rw [closure_Ioi]
    exact (show (0 : ℝ) ≤ 0 from le_rfl)
  have hh := hc hz
  simpa [radialSteadyRadialResidual, h0, sub_eq_zero] using hh

/-- The two scalar profile equations are equivalent to the actual global
steady soliton equation in dimension three. This does not construct a solution. -/
theorem radialOriginMetric_gradientRicciSoliton_zero_iff
    (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (hdim : Module.finrank ℝ E = 3) :
    gradientRicciSoliton (radialOriginMetric A hA h0 hne)
      (radialOriginPotential B hB : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) 0 ↔
    ∀ s : ℝ, 0 < s → radialSteadyRadialResidual A B s = 0 ∧
      radialSteadyTangentialResidual A B s = 0 := by
  constructor
  · intro hsol s hs
    let b : OrthonormalBasis (Fin 3) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
    let x : E := Real.sqrt s • b 0
    have hxx : ‖x‖ ^ 2 = s := by
      simp only [x, norm_smul, b.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg s), Real.sq_sqrt hs.le]
    have hx : x ≠ 0 := by
      intro hz
      rw [hz, norm_zero, zero_pow (by decide)] at hxx
      linarith
    have hxb : ⟪x, b 1⟫_ℝ = 0 := by
      simp [x, real_inner_smul_left]
    have hb : ⟪b 1, b 1⟫_ℝ = 1 := by simp
    have htan := hsol x (b 1) (b 1)
    change ricciTensor (radialOriginMetric A hA h0 hne) x (b 1) (b 1) +
      hessFun (radialOriginMetric A hA h0 hne) (fun y : E => B (‖y‖ ^ 2)) x (b 1) (b 1) = _ at htan
    rw [radialOriginMetric_steady_defect A B hA hB h0 hne hdim x (b 1) (b 1) hx] at htan
    simp only [hxx, hxb, hb, mul_one, mul_zero, add_zero, zero_div, zero_mul] at htan
    have ht : radialSteadyTangentialResidual A B s = 0 :=
      (div_eq_zero_iff.mp htan).resolve_right (ne_of_gt hs)
    have hrad := hsol x x x
    change ricciTensor (radialOriginMetric A hA h0 hne) x x x +
      hessFun (radialOriginMetric A hA h0 hne) (fun y : E => B (‖y‖ ^ 2)) x x x = _ at hrad
    rw [radialOriginMetric_steady_defect A B hA hB h0 hne hdim x x x hx] at hrad
    simp only [hxx, real_inner_self_eq_norm_sq, ht, zero_div, zero_mul, zero_add,
      sub_zero] at hrad
    have han := hne s hs.le
    field_simp at hrad
    refine ⟨?_, ht⟩
    nlinarith
  · intro heq x u v
    change E at u v
    have hcompat := radialSteadyRadialResidual_origin_compatibility
      (hA.of_le (by simp)) (hB.of_le (by simp)) h0 (fun s hs => (heq s hs).1)
    change ricciTensor (radialOriginMetric A hA h0 hne) x u v +
      hessFun (radialOriginMetric A hA h0 hne) (fun y : E => B (‖y‖ ^ 2)) x u v = _
    by_cases hx : x = 0
    · subst x
      rw [radialOriginMetric_ricci_zero (E := E) A hA h0 hne u v,
        hessFun_comp_norm_sq_zero (F := E) (radialOriginMetric A hA h0 hne) hB u v, hcompat, hdim]
      norm_num
      ring
    · have hs : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      rw [radialOriginMetric_steady_defect A B hA hB h0 hne hdim x u v hx]
      simp [(heq (‖x‖ ^ 2) hs).1, (heq (‖x‖ ^ 2) hs).2]

end DifferentialGeometry.Geometry
