/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.NormLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.OuterDominantStrips

/-! # Passing Ricci corrections and spherical level norms through the blow-down -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- Subtraction of one Ricci multiple in the rescaled bilinear form shifts the
coefficient of the original tensor by exactly the product of height and error. -/
theorem moving_form_corrected (C : NormalEndChart g f) (H : Two) {R d : ℝ} (hr : 0 < R)
    (hd : 0 < d) (c b₀ t : ℝ) (y : Cart) :
    normalMovingForm C R (R*d)⁻¹ t (correctedStrain g H c) y -
        b₀ • normalMovingForm C R 1 t (metricRicci g) y =
      normalMovingForm C R (R*d)⁻¹ t (correctedStrain g H (c+R*d*b₀)) y := by
  ext v w
  change normalMovingForm C R (R*d)⁻¹ t (correctedStrain g H c) y v w -
      b₀ * normalMovingForm C R 1 t (metricRicci g) y v w = _
  simp only [normalMovingForm_apply,normalMovingTensor]
  let p := normalMovingMap C R t y
  let D := mfderiv I₄ I₄ (normalMovingMap C R t) y
  let V := vec2 (I := I₄) (D v) (D w)
  change (R*d)⁻¹ * (H p V - c * metricRicci g p V) - b₀ * (1 * metricRicci g p V) =
    (R*d)⁻¹ * (H p V - (c+R*d*b₀) * metricRicci g p V)
  field_simp
  ring

omit [T3Space M] in
theorem normalMovingMap_unit (C : NormalEndChart g f) (R τ : ℝ) {y : Cart} (hy : ‖y‖ = 1) :
    normalMovingMap C R (1-τ) y = C.chart ((τ * R) • y) := by
  simp [normalMovingMap,logPolarMap_eq,movingHeight,radialDirection,hy,mul_comm]

theorem corrected_level_matrix_norm (C : NormalEndChart g f) (H : Two) {R d τ : ℝ} (hr : 0 < R)
    (hd : 0 < d) (hlevel : C.start < τ * R) (c b₀ : ℝ) {y : Cart} (hy : ‖y‖ = 1) :
    let t := 1-τ
    let G := polarGramModel C R t y
    let U := normalMovingForm C R (R*d)⁻¹ t (correctedStrain g H c) y
    let V := normalMovingForm C R 1 t (metricRicci g) y
    let z := C.chart ((τ * R) • y)
    √(matrixTensorNormSq (formMatrix G) (formMatrix (U-b₀ • V))) =
      covariantJetSize g (correctedStrain g H (c+R*d*b₀)) 0 z / d := by
  dsimp only
  rw [moving_form_corrected C H hr hd c b₀]
  have hY : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hstart : C.start < movingHeight R (1-τ) (Real.log ‖y‖) := by
    simpa [movingHeight,hy,mul_comm] using hlevel
  rw [moving_normSq_matrix C hr hY hstart,normalMovingMap_unit C R τ hy,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rw [abs_of_pos (mul_pos hr (inv_pos.mpr (mul_pos hr hd)))]
  have hz : R * (R*d)⁻¹ = d⁻¹ := by field_simp
  rw [hz,div_eq_inv_mul]
  rfl

/-- The half-time bound for each normalized tensor is exact on the zero
axial slice, independently of the direction at which it is evaluated. -/
theorem outer_dominant_half_time_norm (C : NormalEndChart g f) (A : Two) (n : ℕ) {a s : ℝ}
    (ha : C.start < a) (has : a ≤ (1 / 2) * s)
    (hmax : ∀ c : ℝ, ∀ r ∈ Icc a s,
      r ^ n * ‖onLevel C A r - c • onLevel C (metricRicci g) r‖ ≤
        max (a ^ n * ‖onLevel C A a - c • onLevel C (metricRicci g) a‖)
          (s ^ n * ‖onLevel C A s - c • onLevel C (metricRicci g) s‖))
    (hout : let c := bestCoefficient (onLevel C A s) (onLevel C (metricRicci g) s)
      a ^ n * ‖onLevel C A a - c • onLevel C (metricRicci g) a‖ <
        s ^ n * modeError (onLevel C A s) (onLevel C (metricRicci g) s)) {y : Cart} (hy : ‖y‖ = 1) :
    let c := bestCoefficient (onLevel C A s) (onLevel C (metricRicci g) s)
    let d := modeError (onLevel C A s) (onLevel C (metricRicci g) s)
    √(matrixTensorNormSq (formMatrix (polarGramModel C s (1 / 2) y))
      (formMatrix (normalMovingForm C s (s*d)⁻¹ (1 / 2) (correctedStrain g A c) y))) ≤
      (2 : ℝ)^n := by
  let c := bestCoefficient (onLevel C A s) (onLevel C (metricRicci g) s)
  let d := modeError (onLevel C A s) (onLevel C (metricRicci g) s)
  have hs : 0 < s := by linarith [C.start_pos]
  have hp := outer_dominant_point_bound C A n ha (by linarith : a ≤ s) hmax hout
  let p := C.chart (((1 / 2 : ℝ)*s) • y)
  have hpot : f p = (1 / 2) * s := C.potential_ray (ha.trans_le has) hy
  have hd : 0 < d := hp.1
  change √(matrixTensorNormSq (formMatrix (polarGramModel C s (1 / 2) y))
    (formMatrix (normalMovingForm C s (s*d)⁻¹ (1 / 2) (correctedStrain g A c) y))) ≤ _
  have he := corrected_level_matrix_norm C A hs hd (ha.trans_le has) c 0 hy
  simp only [zero_smul,sub_zero,mul_zero,add_zero,
    show (1 - (1 / 2) : ℝ) = 1/2 by norm_num] at he
  rw [he]
  apply (div_le_iff₀ hp.1).mpr
  have h := hp.2 p (hpot ▸ has) (by rw [hpot]; linarith)
  rwa [hpot,show s / ((1 / 2) * s) = 2 by field_simp] at h

end BryantLaw
