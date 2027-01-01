/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.NormalRotation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.RescaledCurvature
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.MetricDual

/-! # Decay of scalar-curvature derivatives in the transported normal chart

Metric contractions preserve the scale of the given curvature estimates. The
radial-radial strain of a lifted rotation is consequently of order `1/f`.
-/

noncomputable section
open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
namespace BryantBlueprint.NormalEndChart

local notation "E" => Euc 4
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : E → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; E, (TangentSpace I₄ : M → Type _)⟯

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

/-- The scalar curvature as a smooth covariant tensor of rank zero. -/
def scalarCurvatureTensor (g : SmoothRiemannianMetric I₄ M) :=
  metricTraceFirstTwoField g (metricRicci g)

theorem scalarCurvatureTensor_apply (x : M) (vs : Fin 0 → TangentSpace I₄ x) :
    scalarCurvatureTensor g x vs = metricScalarAt g x := by
  rw [Subsingleton.elim vs Fin.elim0]
  simp only [scalarCurvatureTensor, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply, traceFirstTwo_elim0, metricScalarAt_def]
  rfl

/-- The `k`th covariant derivative of scalar curvature obeys the same rescaled
bound as the `k`th covariant derivative of the Riemann tensor. -/
theorem ScaledCurvatureEstimates.scalar_covariant_decay (h : C.ScaledCurvatureEstimates) (k : ℕ) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, normSq0S g (C.chart x) (0 + k)
      (iterCov g 0 (scalarCurvatureTensor g) k (C.chart x)) ≤ K / ‖x‖ ^ (2 + k) := by
  obtain ⟨K, hK, hb⟩ := h k
  let d := (Module.finrank ℝ E : ℝ)
  let J := d ^ ((0 + k) + 2) * d ^ ((2 + k) + 2)
  have hJ : 0 ≤ J := by dsimp [J, d]; positivity
  refine ⟨J * K, mul_nonneg hJ hK, ?_⟩
  filter_upwards [hb] with x hx
  let y := C.chart x
  have h₁ := iterCov_metricTrace_normSq_le (r := 0) g (metricRicci g) k y
  have he : metricRicci g = metricTraceCovariantFourField g (metricRm04 g) :=
    levi_civita_ricci_section_eq_riemann_trace g
  have h₂ := iterRic_normSq_le g (metricRm04 g) k y
  rw [← he] at h₂
  have hj : 0 ≤ d ^ ((0 + k) + 2) := by dsimp [d]; positivity
  calc
    _ ≤ _ := h₁
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hj
    _ = J * normSq0S g y (4 + k) (iterCov g 4 (metricRm04 g) k y) := (mul_assoc _ _ _).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left hx hJ).trans_eq (mul_div_assoc _ _ _).symm

/-- The first covariant derivative of the rank-zero curvature tensor evaluates
to the ordinary derivative of the scalar curvature. -/
theorem scalarCurvatureTensor_covStep_apply (y : M) (v : TangentSpace I₄ y) :
    iterCov g 0 (scalarCurvatureTensor g) 1 y (fun _ => v) =
      mvfderiv I₄ (metricScalarAt g) y v := by
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I₄) (F := E) (V := TangentSpace I₄)
    (n := (⊤ : ℕ∞)) y v
  let A := scalarCurvatureTensor g
  have h := (totalNabla0S_realizes 0 (LeviCivita g) A
    (totalNabla0S_regularity 0 (LeviCivita g) (metricCov_smooth g) A)).eval_smooth_slots X
    (fun i => Fin.elim0 i) y
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
  have he : (fun a : M => A a (fun i => (Fin.elim0 i : Vec) a)) = metricScalarAt g :=
    funext fun a => scalarCurvatureTensor_apply a _
  rw [he, hX] at h
  convert h using 1
  apply congrArg _
  funext i
  fin_cases i
  rfl

/-- Uniform differential bound in the invariant metric norm for every tangent slot,
obtained by contracting the first rescaled derivative of Riemann. -/
theorem ScaledCurvatureEstimates.scalar_differential_sq (h : C.ScaledCurvatureEstimates) :
    ∃ K ≥ 0, ∀ᶠ x in L∞, ∀ v : TangentSpace I₄ (C.chart x),
      (mvfderiv I₄ (metricScalarAt g) (C.chart x) v) ^ 2 ≤
        (K / ‖x‖ ^ 3) * g.inner (C.chart x) v v := by
  obtain ⟨K, hK, hb⟩ := h.scalar_covariant_decay C 1
  refine ⟨K, hK, ?_⟩
  filter_upwards [hb] with x hx
  intro v
  let y := C.chart x
  let T := iterCov g 0 (scalarCurvatureTensor g) 1 y
  obtain ⟨b, hb⟩ := Tensor0SBundle.exists_orthonormal_basis g y
  have hT := abs_apply_le_sqrt_normSq0S g y 1 b hb T (fun _ => v)
  rw [Fin.prod_univ_one] at hT
  have h₁ : 0 ≤ normSq0S g y 1 T := normSq0S_nonneg _ _ _ _
  have h₂ : 0 ≤ g.inner y v v := metric_inner_self_nonneg g y v
  rw [← scalarCurvatureTensor_covStep_apply (g := g)]
  have hval : T (fun _ => v) ^ 2 ≤ normSq0S g y 1 T * g.inner y v v := by
    calc
      _ = |T (fun _ => v)| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hT 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
  exact hval.trans (mul_le_mul_of_nonneg_right hx h₂)


/-- Pulling back the scalar differential to the normal chart agrees with the ordinary
Fréchet derivative there. -/
theorem fderiv_chartScalar_apply {x : E} (hx : x ∈ C.chart.source) (v : E) :
    fderiv ℝ C.chartScalar x v =
      mvfderiv I₄ (metricScalarAt g) (C.chart x) (mfderiv I₄ I₄ C.chart x v) := by
  have h := mfderiv_comp x ((metricScalar_smooth g).mdifferentiable (by simp) (C.chart x))
    ((C.chart.contMDiffOn.contMDiffAt (C.chart.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp))
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun L : E →L[ℝ] ℝ => L v) h

/-- A tangentially transported round rotation differentiates scalar curvature at most
by a constant times `1/f` in the original normal coordinates. -/
theorem ScaledCurvatureEstimates.rotation_scalar_decay (hc : C.ScaledCurvatureEstimates)
    (hr : C.UniformRoundLimit) (A : E →L[ℝ] E) (hA : ∀ v, ⟪v, A v⟫_ℝ = 0) :
    ∃ B ≥ 0, ∀ᶠ x in L∞, ‖x‖ * |fderiv ℝ C.chartScalar x (A x)| ≤ B := by
  obtain ⟨K, hK, hcov⟩ := hc.scalar_differential_sq C
  let B := √(K * (8 * ‖A‖ ^ 2))
  refine ⟨B, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hcov, hr.rotation_length_sq A hA,
    tendsto_comap.eventually (eventually_gt_atTop C.start)] with x h₁ h₂ hx
  have hp := C.start_pos.trans hx
  rw [C.fderiv_chartScalar_apply ((C.source_iff x).mpr hx)]
  let V := mfderiv I₄ I₄ C.chart x (A x)
  let d := mvfderiv I₄ (metricScalarAt g) (C.chart x) V
  have h' : d ^ 2 ≤ K / ‖x‖ ^ 3 * C.gram x (A x) (A x) := h₁ V
  have h'' := h'.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hmul : (‖x‖ * |d|) ^ 2 ≤ K * (8 * ‖A‖ ^ 2) := by
    have h₃ := (mul_le_mul_of_nonneg_left h'' (sq_nonneg ‖x‖))
    rw [show ‖x‖ ^ 2 * (K / ‖x‖ ^ 3 * (8 * ‖A‖ ^ 2 * ‖x‖)) = K * (8 * ‖A‖ ^ 2) by
      field_simp [hp.ne']] at h₃
    simpa only [mul_pow, sq_abs] using h₃
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr hmul

/-- In particular the uncorrected Lie strain's radial-radial entry has order `1/f`.
The two mixed radial-angular entries vanish by `rotationStrainForm_radial_tangent`. -/
theorem ScaledCurvatureEstimates.rotation_radial_strain_decay (hc : C.ScaledCurvatureEstimates)
    (hr : C.UniformRoundLimit)
    (hl : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) L∞ (𝓝 (3 / 2 : ℝ)))
    (A : E →L[ℝ] E) (hA : ∀ v, ⟪v, A v⟫_ℝ = 0) :
    ∃ B ≥ 0, ∀ᶠ x in L∞, ‖x‖ *
      |rotationStrainForm C.gram x A (radialDirection x) (radialDirection x)| ≤ B := by
  obtain ⟨B, hB, h⟩ := hc.rotation_scalar_decay C hr A hA
  refine ⟨4 * B, by positivity, ?_⟩
  have hR : Tendsto C.chartScalar L∞ (𝓝 0) := C.scalar_zero_of_leading hl
  filter_upwards [h, hR.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    tendsto_comap.eventually (eventually_gt_atTop C.start)] with x hx hRx hxs
  have hpos : 0 < 1 - C.chartScalar x := by linarith
  rw [C.rotationStrainForm_radial_self A ((C.source_iff x).mpr hxs) (by linarith) (hA x),
    abs_div, abs_of_nonneg (sq_nonneg (1 - C.chartScalar x)), ← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  have hb : 1 / 4 ≤ (1 - C.chartScalar x) ^ 2 := by
    nlinarith only [sq_nonneg ((1 : ℝ) / 2 - C.chartScalar x), hRx.le]
  nlinarith only [hx, mul_le_mul_of_nonneg_left hb hB]

end BryantBlueprint.NormalEndChart
