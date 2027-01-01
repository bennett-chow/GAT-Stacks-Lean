/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.RadialCutoffOperator
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Chart
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Radial cutoff and derivative estimates in a uniformizing chart -/

noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.CutoffProfile
open scoped Manifold ContDiff Topology
namespace BryantOrbifold.Chart
variable {X : Type*} [TopologicalSpace X] (c : Chart X)

/-- Smooth squared coordinate radius, including the chart center. -/
def radiusSquare : C^∞⟮model, c.Domain; ℝ⟯ :=
  ⟨fun z => ‖z.val‖ ^ 2, (contDiff_norm_sq ℝ).contMDiff.comp (contMDiff_subtype_val
    (I := model) (U := ballOpen c.radius))⟩

theorem radiusSquare_gradient_origin (g : SmoothRiemannianMetric model c.Domain) :
    gradFun g c.radiusSquare c.origin = 0 := by
  apply gradFun_eq_zero_of_mfderiv_eq_zero
  let D : V → ℝ := fun v => ‖v‖^2
  have hd : MDifferentiableAt model 𝓘(ℝ,ℝ) D (0 : V) :=
    (contDiff_norm_sq ℝ : ContDiff ℝ ∞ _).contMDiff.mdifferentiable (by simp) _
  have hval := (contMDiff_subtype_val (I := model) (n := ∞) (U := ballOpen c.radius))
    |>.mdifferentiable (by simp) c.origin
  change mfderiv model 𝓘(ℝ,ℝ) (D ∘ Subtype.val) c.origin = 0
  rw [mfderiv_comp c.origin hd hval]
  change (mfderiv model 𝓘(ℝ,ℝ) D 0).comp _ = 0
  rw [mfderiv_eq_fderiv, show fderiv ℝ D 0 = 0 from by
    simp [D, fderiv_norm_sq_apply]]
  ext v
  rfl

/-- The one-variable profile entering the radius-`r` cutoff. -/
def radialProfile (r t : ℝ) : ℝ := value ((r^2)⁻¹ * t)

theorem radialProfile_smooth (r : ℝ) : ContDiff ℝ ∞ (radialProfile r) :=
  contDiff.comp (contDiff_const.mul contDiff_id)

theorem radialProfile_deriv (r t : ℝ) : deriv (radialProfile r) t =
    (r^2)⁻¹ * deriv value ((r^2)⁻¹*t) :=
  deriv_comp_mul_left _ _ _

theorem radialProfile_deriv2 (r t : ℝ) : deriv (deriv (radialProfile r)) t =
    (r^2)⁻¹ * ((r^2)⁻¹ * deriv (deriv value) ((r^2)⁻¹*t)) := by
  rw [funext (radialProfile_deriv r), deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]

/-- Multiplication by the volume scale cancels the first two singular
powers in derivatives of the dilated profile. -/
theorem radialProfile_scaled_bounds {r : ℝ} (hr : 0 < r) (t : ℝ) :
    r ^ 4 * |radialProfile r t| ≤ r ^ 4 ∧
    r ^ 4 * |deriv (radialProfile r) t| ≤ derivBound * r ^ 2 ∧
    r ^ 4 * |deriv (deriv (radialProfile r)) t| ≤ derivBound := by
  let a := (r ^ 2)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : r ^ 4 * a = r ^ 2 := by dsimp [a]; field_simp
  have he' : r ^ 2 * a = 1 := by dsimp [a]; field_simp
  have h0 := mem_Icc (a * t)
  refine ⟨?_, ?_, ?_⟩
  · change r ^ 4 * |value (a * t)| ≤ _
    rw [abs_of_nonneg h0.1]
    exact mul_le_of_le_one_right (by positivity) h0.2
  · rw [radialProfile_deriv, abs_mul]
    change r ^ 4 * (|a| * _) ≤ _
    rw [abs_of_nonneg ha, ← mul_assoc, he, mul_comm derivBound]
    exact mul_le_mul_of_nonneg_left (abs_deriv_le_derivBound _) (by positivity)
  · rw [radialProfile_deriv2, abs_mul, abs_mul]
    change r ^ 4 * (|a| * (|a| * _)) ≤ _
    rw [abs_of_nonneg ha, ← mul_assoc, he, ← mul_assoc, he', one_mul]
    exact abs_deriv2_le_derivBound _

/-- A smooth bump equal to one near the origin and supported within twice
the nominated radius. -/
def radialCutoff (r : ℝ) : C^∞⟮model, c.Domain; ℝ⟯ :=
  ⟨fun z => radialProfile r (c.radiusSquare z),
    (radialProfile_smooth r).contMDiff.comp c.radiusSquare.contMDiff⟩

theorem radialCutoff_one {r : ℝ} (hr : 0 < r) {z : c.Domain} (hz : ‖z.val‖ ≤ r) :
    c.radialCutoff r z = 1 := by
  apply one_of_le_one
  apply (inv_mul_le_iff₀ (sq_pos_of_pos hr)).mpr
  change ‖z.val‖^2 ≤ r^2 * 1
  simpa only [mul_one] using (sq_le_sq₀ (norm_nonneg _) hr.le).mpr hz

theorem radialCutoff_zero {r : ℝ} (hr : 0 < r) {z : c.Domain} (hz : 2 * r ≤ ‖z.val‖) :
    c.radialCutoff r z = 0 := by
  apply zero_of_two_le
  apply (le_inv_mul_iff₀ (sq_pos_of_pos hr)).mpr
  change r ^ 2 * 2 ≤ ‖z.val‖ ^ 2
  nlinarith [(sq_le_sq₀ (show 0 ≤ 2 * r by positivity) (norm_nonneg _)).mpr hz,
    sq_nonneg r]

end BryantOrbifold.Chart
