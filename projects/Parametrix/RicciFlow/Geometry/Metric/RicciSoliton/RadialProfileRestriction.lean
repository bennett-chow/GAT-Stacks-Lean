/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.RadialProfileEquations
import RicciFlow.Geometry.Metric.RicciSoliton.Restriction

/-! # Actual radial profile equations on a bounded open ball

The equations are required only at squared radii belonging to the ball.
Origin compatibility is derived, and no global steady equation is asserted.
-/

noncomputable section
open Set
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.Geometry
open Riemannian Curvature Operator

/-- Vanishing of the radial residual on any nonempty right interval forces
origin compatibility, without an equation outside that interval. -/
theorem radialSteadyRadialResidual_origin_compatibility_of_pos_lt
    {A B : ℝ → ℝ} (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (h0 : A 0 = 1)
    {a : ℝ} (ha : 0 < a)
    (heq : ∀ s : ℝ, 0 < s → s < a → radialSteadyRadialResidual A B s = 0) :
    deriv B 0 = 6 * deriv A 0 := by
  have hOn : EqOn (radialSteadyRadialResidual A B) (fun _ => 0) (Ioo 0 a) :=
    fun s hs => heq s hs.1 hs.2
  have hc := hOn.closure (continuous_radialSteadyRadialResidual hA hB) continuous_const
  have hz : (0 : ℝ) ∈ closure (Ioo 0 a) := by
    rw [closure_Ioo (ne_of_lt ha)]
    exact ⟨le_rfl, ha.le⟩
  have hh := hc hz
  simpa [radialSteadyRadialResidual, h0, sub_eq_zero] using hh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The genuine restricted metric and potential are steady exactly when the
profile equations hold on the same positive squared radii, in dimension three. -/
theorem radialOriginMetric_restrictOpen_gradientRicciSoliton_zero_iff
    (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (hdim : Module.finrank ℝ E = 3)
    (R : ℝ) (hR : 0 < R) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    gradientRicciSoliton ((radialOriginMetric A hA h0 hne).restrictOpen U)
      ((radialOriginPotential B hB : C^∞⟮𝓘(ℝ, E), E; ℝ⟯).comp
        ⟨Subtype.val, contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U)⟩) 0 ↔
    ∀ s : ℝ, 0 < s → s < R ^ 2 → radialSteadyRadialResidual A B s = 0 ∧
      radialSteadyTangentialResidual A B s = 0 := by
  dsimp only
  rw [gradientRicciSoliton_restrictOpen_iff]
  constructor
  · intro hsol s hs hsR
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
    have hxU : x ∈ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith [norm_nonneg x]
    have htan := hsol x hxU (b 1) (b 1)
    change ricciTensor (radialOriginMetric A hA h0 hne) x (b 1) (b 1) +
      hessFun (radialOriginMetric A hA h0 hne) (fun y : E => B (‖y‖ ^ 2)) x (b 1) (b 1) = _ at htan
    rw [radialOriginMetric_steady_defect A B hA hB h0 hne hdim x (b 1) (b 1) hx] at htan
    simp only [hxx, hxb, hb, mul_one, mul_zero, add_zero, zero_div, zero_mul] at htan
    have ht : radialSteadyTangentialResidual A B s = 0 :=
      (div_eq_zero_iff.mp htan).resolve_right (ne_of_gt hs)
    have hrad := hsol x hxU x x
    change ricciTensor (radialOriginMetric A hA h0 hne) x x x +
      hessFun (radialOriginMetric A hA h0 hne) (fun y : E => B (‖y‖ ^ 2)) x x x = _ at hrad
    rw [radialOriginMetric_steady_defect A B hA hB h0 hne hdim x x x hx] at hrad
    simp only [hxx, real_inner_self_eq_norm_sq, ht, zero_div, zero_mul, zero_add,
      sub_zero] at hrad
    have han := hne s hs.le
    field_simp at hrad
    refine ⟨?_, ht⟩
    nlinarith
  · intro heq x hxU u v
    change x ∈ Metric.ball (0 : E) R at hxU
    change E at u v
    have hcompat := radialSteadyRadialResidual_origin_compatibility_of_pos_lt
      (hA.of_le (by simp)) (hB.of_le (by simp)) h0
      (sq_pos_of_pos hR) (fun s hs hsR => (heq s hs hsR).1)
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
      have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hxU
      have hsR : ‖x‖ ^ 2 < R ^ 2 := (sq_lt_sq₀ (norm_nonneg x) hR.le).mpr hxR
      simp [(heq (‖x‖ ^ 2) hs hsR).1, (heq (‖x‖ ^ 2) hs hsR).2]


end DifferentialGeometry.Geometry
