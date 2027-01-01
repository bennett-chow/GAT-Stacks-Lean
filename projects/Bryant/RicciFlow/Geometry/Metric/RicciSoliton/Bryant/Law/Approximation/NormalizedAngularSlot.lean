/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RicciDeviation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.SmoothReduction

/-! # Converting normalized angular slots into geometric unit slots -/

noncomputable section
open Set Manifold Filter
open scoped ContDiff Manifold Topology InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

omit [T3Space M] in
/-- In the inverse-ellipticity region, every geometric horizontal unit vector is the
rescaling of a chart angular direction in the fixed unit ball. -/
theorem exists_normalized_angular_slot {s : ℝ} (hs : C.start < s) {θ : E₄} (hθ : ‖θ‖ = 1)
    (hg : ∀ z, ‖z‖ ^ 2 ≤ s * C.gram (s • θ) z z)
    (V : TangentSpace I₄ (C.chart (s • θ))) (hu : g.inner _ V V = 1)
    (ho : g.inner _ (gradFun g f (C.chart (s • θ))) V = 0) :
    ∃ v : E₄, ‖angularPart θ v‖ ≤ 1 ∧
      mfderiv I₄ I₄ C.chart (s • θ) (angularPart θ v) = (√s)⁻¹ • V := by
  let x := s • θ
  let y := C.chart x
  let π : E₄ →L[ℝ] TangentSpace I₄ y := mfderiv I₄ I₄ C.chart x
  let a := (√s)⁻¹
  have hr := C.start_pos.trans hs
  have hx := C.ray_mem hs hθ
  let F := (C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hx).mfderivToContinuousLinearEquiv (by simp)
  let v : E₄ := F.symm (a • V)
  have hv : π v = a • V := F.apply_symm_apply _
  have hvorth : ⟪θ, v⟫_ℝ = 0 := by
    have h := C.gradient_chart hx v
    change g.inner y (gradFun g f y) (π v) = ⟪radialDirection x, v⟫_ℝ at h
    rw [show radialDirection x = θ from radialDirection_ray hr hθ, hv,
      (g.inner y (gradFun g f y)).map_smul, smul_eq_mul, ho, mul_zero] at h
    exact h.symm
  have hP : angularPart θ v = v := by simp [angularPart, hvorth]
  refine ⟨v, ?_, by rwa [hP]⟩
  rw [hP]
  have h := hg v
  have hscale : C.gram x v v = a^2 := by
    change g.inner y (π v) (π v) = a^2
    rw [hv, (g.inner y).map_smul, smul_apply, (g.inner y V).map_smul,
      smul_eq_mul, smul_eq_mul, hu, mul_one, sq]
  rw [hscale] at h
  have hr' : s*a^2 = 1 := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt hr.le, mul_inv_cancel₀ hr.ne']
  rw [hr'] at h
  nlinarith only [h, norm_nonneg v]

/-- On normalized slots the angular evolution defect directly measures the horizontal
part of the intrinsic deviation, after subtracting a scalar term with known limit. -/
theorem scaled_horizontal_deviation {s : ℝ} (hs : C.start < s) {θ : E₄}
    (v w : E₄) (V W : TangentSpace I₄ (C.chart (s • θ)))
    (hV : mfderiv I₄ I₄ C.chart (s • θ) (angularPart θ v) = (√s)⁻¹ • V)
    (hW : mfderiv I₄ I₄ C.chart (s • θ) (angularPart θ w) = (√s)⁻¹ • W)
    (ho : g.inner _ (gradFun g f (C.chart (s • θ))) V = 0)
    (hR : C.chartScalar (s • θ) < 1) :
    let y := C.chart (s • θ)
    let R := metricScalarAt g y
    s * brendleDeviation g f y (vec2 (I := I₄) V W) =
      3/2*(1-R)*C.angularEvolutionDefect s θ v w +
        (3/2*(1-R)-s*R) * g.inner y V W := by
  let x := s • θ
  let y := C.chart x
  let R := metricScalarAt g y
  let a := (√s)⁻¹
  let G := g.inner y
  let Rc := ricciTensor g y
  have hr := C.start_pos.trans hs
  have hne : 1-R ≠ 0 := (sub_pos.mpr hR).ne'
  have hscale : s*a^2 = 1 := by
    dsimp only [a]
    rw [inv_pow, Real.sq_sqrt hr.le, mul_inv_cancel₀ hr.ne']
  have hG : C.angularForm s θ v w = s*G V W := by
    unfold angularForm chartForm
    dsimp only
    rw [hV, hW]
    change s^2*G (a • V) (a • W) = _
    rw [G.map_smul, smul_apply, (G V).map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination s*(G V W)*hscale
  have hRc : C.angularRicciForm s θ v w = s*Rc V W := by
    unfold angularRicciForm
    rw [hV, hW]
    change s^2*Rc (a • V) (a • W) = _
    rw [Rc.map_smul, smul_apply, (Rc V).map_smul, smul_eq_mul, smul_eq_mul]
    linear_combination s*(Rc V W)*hscale
  dsimp only
  rw [brendleDeviation_apply, ho, zero_mul, sub_zero, angularEvolutionDefect, hG, hRc]
  change s*(3*Rc V W-R*G V W) =
    3/2*(1-R)*(2*(1-R)⁻¹*(s*Rc V W)-s*G V W/s)+(3/2*(1-R)-s*R)*G V W
  field_simp [hr.ne', hne]
  ring

end BryantBlueprint.NormalEndChart
