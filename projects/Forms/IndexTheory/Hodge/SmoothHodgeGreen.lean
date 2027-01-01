import IndexTheory.Analysis.HodgeCurvatureSymmetry
import IndexTheory.Analysis.SmoothAlternatingPotentialOrthogonality
import IndexTheory.Geometry.HodgeLaplacianEndpoints

/-! # The actual smooth Hodge Green operator in every dimension and degree

The curvature field is the geometric Weitzenböck term. The shifted variational
resolvent and its reduced inverse supply the same smooth forms through faithful
L² realization. Dimension zero is the finite-dimensional endpoint, with identity
harmonic projection and zero Green map. No analytic producer is supplied by callers.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory
open Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless]

omit [I.Boundaryless] in
private theorem form_inner_sub_left (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α β γ : DifferentialForm I M k) :
    metricFormL2Inner g (α - β) γ = metricFormL2Inner g α γ - metricFormL2Inner g β γ := by
  have h := metricFormL2Inner_add_left g (α - β) β γ
  rw [sub_add_cancel] at h
  linarith

/-- The actual curvature endomorphism on completed alternating tensors. -/
def hodgeCurvaturePotentialL2 (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (tensorL2AlternatingProjection g k).range →L[ℝ]
      (tensorL2AlternatingProjection g k).range :=
  alternatingHomTensorRSFieldL2 g k (metricTensorFormCurvaturePotential g k)
    (metricTensorFormCurvaturePotential_alternatingProjection g k)

/-- The completed alternating potential is the restriction of the same smooth
curvature field used in the actual Weitzenböck identity. -/
theorem hodgeCurvaturePotentialL2_realizes (g : SmoothRiemannianMetric I M) (k : ℕ)
    (u : (tensorL2AlternatingProjection g k).range) :
    homTensorRSFieldL2 g k k (metricTensorFormCurvaturePotential g k)
      (u : TensorL2 0 k g) = (hodgeCurvaturePotentialL2 g k u : TensorL2 0 k g) := rfl

/-- The completed actual curvature potential is symmetric for its L² metric. -/
theorem hodgeCurvaturePotentialL2_isSymmetric [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (hodgeCurvaturePotentialL2 g k).toLinearMap.IsSymmetric := by
  intro u v
  exact homTensorRSFieldL2_isSymmetric g k (metricTensorFormCurvaturePotential g k)
    (metricTensorFormCurvaturePotential_pointwise_symmetric g k)
    (u : TensorL2 0 k g) (v : TensorL2 0 k g)

/-- The geometric shifted resolvent inverts the actual smooth differential
Hodge Laplacian plus the canonical coercive shift. -/
theorem hodgeResolvent_smoothForm [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    shiftedPotentialResolvent (alternatingTensorInclusion g k)
      (hodgeCurvaturePotentialL2 g k) (le_refl (‖hodgeCurvaturePotentialL2 g k‖ + 1))
      (smoothFormToAlternatingL2 g k
        (metricHodgeLaplacian g k α + (‖hodgeCurvaturePotentialL2 g k‖ + 1) • α)) =
      smoothFormToAlternatingL2 g k α :=
  alternatingPotentialResolvent_smoothForm_of_rough_identity g k
    (metricTensorFormCurvaturePotential g k) (metricHodgeLaplacian g k)
    (rawTensorConnLapSmooth_smoothForm g k) (hodgeCurvaturePotentialL2 g k)
    (hodgeCurvaturePotentialL2_realizes g k) le_rfl α

private def positiveGreen [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  smoothAlternatingPotentialGreen g k (metricTensorFormCurvaturePotential g k)
    (hodgeCurvaturePotentialL2 g k) (hodgeCurvaturePotentialL2_realizes g k)
    (le_refl (‖hodgeCurvaturePotentialL2 g k‖ + 1)) (hodgeCurvaturePotentialL2_isSymmetric g k)

private def positiveProjection [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  smoothAlternatingPotentialProjection g k (metricTensorFormCurvaturePotential g k)
    (hodgeCurvaturePotentialL2 g k) (hodgeCurvaturePotentialL2_realizes g k)
    (le_refl (‖hodgeCurvaturePotentialL2 g k‖ + 1))

/-- The canonical Green operator on actual smooth differential k-forms. -/
def smoothHodgeGreen (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  if hd : Module.finrank ℝ E = 0 then 0 else
    let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    positiveGreen g k

/-- The canonical orthogonal harmonic projection on actual smooth k-forms. -/
def smoothHodgeProjection (g : SmoothRiemannianMetric I M) (k : ℕ) :
    DifferentialForm I M k →ₗ[ℝ] DifferentialForm I M k :=
  if hd : Module.finrank ℝ E = 0 then LinearMap.id else
    let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    positiveProjection g k

/-- In dimension zero Green is zero in every degree. -/
theorem smoothHodgeGreen_eq_zero_of_model_finrank_zero
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 0) (k : ℕ) :
    smoothHodgeGreen g k = 0 := by simp only [smoothHodgeGreen, dite_eq_left hd]

/-- In dimension zero every form is harmonic and the projection is the identity. -/
theorem smoothHodgeProjection_eq_id_of_model_finrank_zero
    (g : SmoothRiemannianMetric I M) (hd : Module.finrank ℝ E = 0) (k : ℕ) :
    smoothHodgeProjection g k = LinearMap.id := by simp only [smoothHodgeProjection, dite_eq_left hd]

private theorem green_positive [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    smoothHodgeGreen g k = positiveGreen g k := by
  simp only [smoothHodgeGreen, dite_eq_right (NeZero.ne (Module.finrank ℝ E))]

private theorem projection_positive [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    smoothHodgeProjection g k = positiveProjection g k := by
  simp only [smoothHodgeProjection, dite_eq_right (NeZero.ne (Module.finrank ℝ E))]

/-- Harmonic projection has actual differential Hodge Laplacian zero. -/
theorem metricHodgeLaplacian_projection (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    metricHodgeLaplacian g k (smoothHodgeProjection g k α) = 0 := by
  by_cases hd : Module.finrank ℝ E = 0
  · rw [metricHodgeLaplacian_eq_zero_of_model_finrank_zero g hd]
    rfl
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    rw [projection_positive]
    exact smoothAlternatingPotential_operator_projection g k _ _
      (hodgeCurvaturePotentialL2_realizes g k) le_rfl (metricHodgeLaplacian g k)
      (hodgeResolvent_smoothForm g k) α

/-- The left Green identity for the actual differential Hodge Laplacian. -/
theorem metricHodgeLaplacian_green (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    metricHodgeLaplacian g k (smoothHodgeGreen g k α) = α - smoothHodgeProjection g k α := by
  by_cases hd : Module.finrank ℝ E = 0
  · rw [smoothHodgeGreen_eq_zero_of_model_finrank_zero g hd,
      smoothHodgeProjection_eq_id_of_model_finrank_zero g hd]
    simp only [LinearMap.zero_apply, LinearMap.id_apply, map_zero, sub_self]
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    rw [green_positive, projection_positive]
    exact smoothAlternatingPotential_operator_green g k _ _
      (hodgeCurvaturePotentialL2_realizes g k) le_rfl (hodgeCurvaturePotentialL2_isSymmetric g k)
      (metricHodgeLaplacian g k) (hodgeResolvent_smoothForm g k) α

/-- The right Green identity holds on actual smooth forms. -/
theorem smoothHodgeGreen_laplacian (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    smoothHodgeGreen g k (metricHodgeLaplacian g k α) = α - smoothHodgeProjection g k α := by
  by_cases hd : Module.finrank ℝ E = 0
  · rw [smoothHodgeGreen_eq_zero_of_model_finrank_zero g hd,
      smoothHodgeProjection_eq_id_of_model_finrank_zero g hd]
    simp only [LinearMap.zero_apply, LinearMap.id_apply, sub_self]
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    rw [green_positive, projection_positive]
    exact smoothAlternatingPotential_green_operator g k _ _
      (hodgeCurvaturePotentialL2_realizes g k) le_rfl (hodgeCurvaturePotentialL2_isSymmetric g k)
      (metricHodgeLaplacian g k) (hodgeResolvent_smoothForm g k) α

/-- The actual smooth harmonic space is finite dimensional in every degree. -/
theorem finiteDimensional_harmonicForms (g : SmoothRiemannianMetric I M) (k : ℕ) :
    FiniteDimensional ℝ (metricHodgeLaplacian g k).ker := by
  by_cases hd : Module.finrank ℝ E = 0
  · exact finiteDimensional_harmonicForms_of_model_finrank_zero g hd k
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    exact finiteDimensional_smoothAlternatingPotential_ker g k
      (hodgeCurvaturePotentialL2 g k) le_rfl (metricHodgeLaplacian g k)
      (hodgeResolvent_smoothForm g k)

/-- The projection fixes exactly the actual harmonic forms. -/
theorem smoothHodgeProjection_eq_self_iff (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    smoothHodgeProjection g k α = α ↔ metricHodgeLaplacian g k α = 0 := by
  constructor
  · intro h
    rw [← h]
    exact metricHodgeLaplacian_projection g k α
  · intro h
    have he := smoothHodgeGreen_laplacian g k α
    rw [h, map_zero] at he
    exact (sub_eq_zero.mp he.symm).symm

/-- The harmonic projection is idempotent. -/
theorem smoothHodgeProjection_idem (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    smoothHodgeProjection g k (smoothHodgeProjection g k α) = smoothHodgeProjection g k α :=
  (smoothHodgeProjection_eq_self_iff g k _).mpr (metricHodgeLaplacian_projection g k α)

/-- Green annihilates the harmonic projection. -/
theorem smoothHodgeGreen_projection (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    smoothHodgeGreen g k (smoothHodgeProjection g k α) = 0 := by
  by_cases hd : Module.finrank ℝ E = 0
  · rw [smoothHodgeGreen_eq_zero_of_model_finrank_zero g hd]
    rfl
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    rw [green_positive, projection_positive]
    exact smoothAlternatingPotentialGreen_projection g k _ _
      (hodgeCurvaturePotentialL2_realizes g k) le_rfl (hodgeCurvaturePotentialL2_isSymmetric g k) α

/-- Green values are orthogonal to the actual harmonic space. -/
theorem smoothHodgeProjection_green (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M k) :
    smoothHodgeProjection g k (smoothHodgeGreen g k α) = 0 := by
  by_cases hd : Module.finrank ℝ E = 0
  · rw [smoothHodgeGreen_eq_zero_of_model_finrank_zero g hd]
    exact map_zero _
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    rw [green_positive, projection_positive]
    exact smoothAlternatingPotentialProjection_green g k _ _
      (hodgeCurvaturePotentialL2_realizes g k) le_rfl (hodgeCurvaturePotentialL2_isSymmetric g k) α

/-- The actual harmonic projection is symmetric for the exterior L² pairing. -/
theorem smoothHodgeProjection_pairing (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α β : DifferentialForm I M k) :
    metricFormL2Inner g (smoothHodgeProjection g k α) β =
      metricFormL2Inner g α (smoothHodgeProjection g k β) := by
  by_cases hd : Module.finrank ℝ E = 0
  · rw [smoothHodgeProjection_eq_id_of_model_finrank_zero g hd]
    rfl
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    rw [projection_positive]
    exact smoothAlternatingPotentialProjection_pairing g k _ _
      (hodgeCurvaturePotentialL2_realizes g k) le_rfl α β

/-- The actual smooth Green operator is symmetric for the exterior L² pairing. -/
theorem smoothHodgeGreen_pairing (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α β : DifferentialForm I M k) :
    metricFormL2Inner g (smoothHodgeGreen g k α) β =
      metricFormL2Inner g α (smoothHodgeGreen g k β) := by
  by_cases hd : Module.finrank ℝ E = 0
  · rw [smoothHodgeGreen_eq_zero_of_model_finrank_zero g hd]
    simp only [LinearMap.zero_apply, metricFormL2Inner_zero_left, metricFormL2Inner_zero_right]
  · let : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    rw [green_positive]
    exact smoothAlternatingPotentialGreen_pairing g k _ _
      (hodgeCurvaturePotentialL2_realizes g k) le_rfl (hodgeCurvaturePotentialL2_isSymmetric g k) α β

/-- The harmonic complement is orthogonal to every actual harmonic form. -/
theorem smoothHodgeProjection_complement_pairing (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α η : DifferentialForm I M k) (hη : metricHodgeLaplacian g k η = 0) :
    metricFormL2Inner g (α - smoothHodgeProjection g k α) η = 0 := by
  rw [form_inner_sub_left, smoothHodgeProjection_pairing,
    (smoothHodgeProjection_eq_self_iff g k η).mpr hη, sub_self]

/-- Characterization of the actual harmonic projection by orthogonality. -/
theorem smoothHodgeProjection_unique (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α β : DifferentialForm I M k) (hβ : metricHodgeLaplacian g k β = 0)
    (horth : ∀ η, metricHodgeLaplacian g k η = 0 → metricFormL2Inner g (α - β) η = 0) :
    β = smoothHodgeProjection g k α := by
  let η := β - smoothHodgeProjection g k α
  have hη : metricHodgeLaplacian g k η = 0 := by
    dsimp only [η]
    rw [map_sub, hβ, metricHodgeLaplacian_projection, sub_self]
  have h₁ := horth η hη
  have h₂ := smoothHodgeProjection_complement_pairing g k α η hη
  have hi : metricFormL2Inner g η η = 0 := by
    dsimp only [η]
    rw [form_inner_sub_left]
    rw [form_inner_sub_left] at h₁ h₂
    linarith
  exact sub_eq_zero.mp ((metricFormL2Inner_self_eq_zero g η).mp hi)

/-- Green is the unique smooth solution with zero harmonic projection. -/
theorem smoothHodgeGreen_unique (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α β : DifferentialForm I M k)
    (hβ : metricHodgeLaplacian g k β = α - smoothHodgeProjection g k α)
    (hPβ : smoothHodgeProjection g k β = 0) : β = smoothHodgeGreen g k α := by
  have h := smoothHodgeGreen_laplacian g k β
  rw [hβ, map_sub, smoothHodgeGreen_projection, hPβ, sub_zero, sub_zero] at h
  exact h.symm

/-- In positive dimension the actual smooth Green value realizes the same
completed reduced-resolvent Green value, with the canonical coercive shift. -/
theorem smoothHodgeGreen_toL2 [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    smoothFormToAlternatingL2 g k (smoothHodgeGreen g k α) =
      shiftedPotentialGreen (alternatingTensorInclusion g k)
        (alternatingTensorInclusion_isCompactOperator g k) (hodgeCurvaturePotentialL2 g k)
        (hodgeCurvaturePotentialL2_isSymmetric g k)
        (le_refl (‖hodgeCurvaturePotentialL2 g k‖ + 1)) (smoothFormToAlternatingL2 g k α) := by
  rw [green_positive]
  exact smoothAlternatingPotentialGreen_toL2 g k _ _
    (hodgeCurvaturePotentialL2_realizes g k) le_rfl (hodgeCurvaturePotentialL2_isSymmetric g k) α

/-- In positive dimension the actual harmonic projection realizes projection
onto the reciprocal-shift eigenspace of the geometric resolvent. -/
theorem smoothHodgeProjection_toL2 [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M k) :
    smoothFormToAlternatingL2 g k (smoothHodgeProjection g k α) =
      (eigenspace (shiftedPotentialResolvent (alternatingTensorInclusion g k)
        (hodgeCurvaturePotentialL2 g k) (le_refl (‖hodgeCurvaturePotentialL2 g k‖ + 1))).toLinearMap
        (‖hodgeCurvaturePotentialL2 g k‖ + 1)⁻¹).starProjection (smoothFormToAlternatingL2 g k α) := by
  rw [projection_positive]
  exact smoothAlternatingPotentialProjection_toL2 g k _ _
    (hodgeCurvaturePotentialL2_realizes g k) le_rfl α

end IndexTheory
