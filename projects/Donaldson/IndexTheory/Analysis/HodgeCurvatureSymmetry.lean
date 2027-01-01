import IndexTheory.Analysis.SmoothFieldSymmetry
import IndexTheory.Analysis.AlternatingHomTensorL2Action
import IndexTheory.Analysis.AlternatingPotentialSmoothCore
import IndexTheory.Analysis.SmoothFormL2Pairing
import IndexTheory.Hodge.HodgeEnergy
import IndexTheory.Geometry.SmoothFormHodgeCurvature

/-! # Symmetry of the actual all-degree Hodge curvature endomorphism -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor.TensorRSRiemannianBundle
open scoped Manifold ContDiff RealInnerProductSpace
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless]

private theorem curvature_form_inner [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α β : DifferentialForm I M k) :
    ⟪(smoothFormToTensor g (smoothFormCurvaturePotential g k α) : TensorL2 0 k g),
        (smoothFormToTensor g β : TensorL2 0 k g)⟫ =
      ⟪(smoothFormToTensor g α : TensorL2 0 k g),
        (smoothFormToTensor g (smoothFormCurvaturePotential g k β) : TensorL2 0 k g)⟫ := by
  let S : SmoothCcTensorH1 g 0 k := ⟨smoothFormToTensor g α⟩
  let T : SmoothCcTensorH1 g 0 k := ⟨smoothFormToTensor g β⟩
  have ha := smoothFormPotential_tensorH1_pairing_of_rough_identity g k
    (metricTensorFormCurvaturePotential g k) (metricHodgeLaplacian g k)
    (rawTensorConnLapSmooth_smoothForm g k) α (T : TensorH1Compl g 0 k)
  have hb := smoothFormPotential_tensorH1_pairing_of_rough_identity g k
    (metricTensorFormCurvaturePotential g k) (metricHodgeLaplacian g k)
    (rawTensorConnLapSmooth_smoothForm g k) β (S : TensorH1Compl g 0 k)
  have hS : TensorH1ComplToTensorL2 g 0 k (S : TensorH1Compl g 0 k) =
      (smoothFormToTensor g α : TensorL2 0 k g) :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 k S
  have hT : TensorH1ComplToTensorL2 g 0 k (T : TensorH1Compl g 0 k) =
      (smoothFormToTensor g β : TensorL2 0 k g) :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 k T
  rw [hT, homTensorRSFieldL2_coe, metricTensorFormCurvaturePotential_smoothForm] at ha
  rw [hS, homTensorRSFieldL2_coe, metricTensorFormCurvaturePotential_smoothForm] at hb
  have hl : ⟪(smoothFormToTensor g (metricHodgeLaplacian g k α) : TensorL2 0 k g),
      (smoothFormToTensor g β : TensorL2 0 k g)⟫ =
      ⟪(smoothFormToTensor g (metricHodgeLaplacian g k β) : TensorL2 0 k g),
        (smoothFormToTensor g α : TensorL2 0 k g)⟫ := by
    rw [smoothFormToTensor_inner, smoothFormToTensor_inner,
      metricHodgeLaplacian_symmetric, metricFormL2Inner_symm]
  have hc : ⟪(T : TensorH1Compl g 0 k), (S : TensorH1Compl g 0 k)⟫ =
      ⟪(S : TensorH1Compl g 0 k), (T : TensorH1Compl g 0 k)⟫ := real_inner_comm _ _
  have hc₀ : ⟪(smoothFormToTensor g β : TensorL2 0 k g), (smoothFormToTensor g α : TensorL2 0 k g)⟫ =
      ⟪(smoothFormToTensor g α : TensorL2 0 k g), (smoothFormToTensor g β : TensorL2 0 k g)⟫ := real_inner_comm _ _
  have hcW : ⟪(smoothFormToTensor g (smoothFormCurvaturePotential g k β) : TensorL2 0 k g),
      (smoothFormToTensor g α : TensorL2 0 k g)⟫ =
      ⟪(smoothFormToTensor g α : TensorL2 0 k g),
        (smoothFormToTensor g (smoothFormCurvaturePotential g k β) : TensorL2 0 k g)⟫ := real_inner_comm _ _
  dsimp only [S, T] at hc
  linarith

/-- The actual completed curvature field is symmetric on its smooth tensor core. -/
theorem metricTensorFormCurvaturePotential_integrated_symmetric
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (k : ℕ) (A B : SmoothCcTensor g 0 k) :
    tensorL2Inner g 0 k
        (homTensorRSFieldApply g 0 k k (metricTensorFormCurvaturePotential g k) A).toFun B.toFun =
      tensorL2Inner g 0 k A.toFun
        (homTensorRSFieldApply g 0 k k (metricTensorFormCurvaturePotential g k) B).toFun := by
  let Q := homTensorRSFieldL2 g k k (metricTensorFormCurvaturePotential g k)
  let P := tensorL2AlternatingProjection g k
  have hp : P.IsSymmetric := (tensorL2AlternatingProjection_isStarProjection g k).isSelfAdjoint.isSymmetric
  have hQA (S : SmoothCcTensor g 0 k) : P (Q (S : TensorL2 0 k g)) = Q (S : TensorL2 0 k g) := by
    dsimp only [P, Q]
    simp only [homTensorRSFieldL2_coe, tensorL2AlternatingProjection_coe,
      metricTensorFormCurvaturePotential_apply, smoothAlternatingProjection_smoothFormToTensor]
  have hm : ⟪Q (A : TensorL2 0 k g), P (B : TensorL2 0 k g)⟫ =
      ⟪P (A : TensorL2 0 k g), Q (B : TensorL2 0 k g)⟫ := by
    dsimp only [Q, P]
    rw [homTensorRSFieldL2_coe, homTensorRSFieldL2_coe,
      metricTensorFormCurvaturePotential_apply, metricTensorFormCurvaturePotential_apply,
      tensorL2AlternatingProjection_coe, tensorL2AlternatingProjection_coe,
      ← smoothFormToTensor_smoothTensorAlternatingForm,
      ← smoothFormToTensor_smoothTensorAlternatingForm]
    exact curvature_form_inner g k (smoothTensorAlternatingForm g A) (smoothTensorAlternatingForm g B)
  have hi : ⟪Q (A : TensorL2 0 k g), (B : TensorL2 0 k g)⟫ =
      ⟪(A : TensorL2 0 k g), Q (B : TensorL2 0 k g)⟫ := by
    calc
      _ = ⟪Q (A : TensorL2 0 k g), P (B : TensorL2 0 k g)⟫ := by
        have h := hp (Q (A : TensorL2 0 k g)) (B : TensorL2 0 k g)
        change ⟪P (Q (A : TensorL2 0 k g)), (B : TensorL2 0 k g)⟫ =
          ⟪Q (A : TensorL2 0 k g), P (B : TensorL2 0 k g)⟫ at h
        rw [hQA] at h
        exact h
      _ = ⟪P (A : TensorL2 0 k g), Q (B : TensorL2 0 k g)⟫ := hm
      _ = _ := by
        have h := hp (A : TensorL2 0 k g) (Q (B : TensorL2 0 k g))
        change ⟪P (A : TensorL2 0 k g), Q (B : TensorL2 0 k g)⟫ =
          ⟪(A : TensorL2 0 k g), P (Q (B : TensorL2 0 k g))⟫ at h
        rw [hQA] at h
        exact h
  dsimp only [Q] at hi
  simpa only [homTensorRSFieldL2_coe, UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def] using hi

/-- Pointwise symmetry is derived from the actual differential and rough
operators on the compact manifold, rather than assumed as geometric data. -/
theorem metricTensorFormCurvaturePotential_pointwise_symmetric
    [NeZero (Module.finrank ℝ E)] (g : SmoothRiemannianMetric I M) (k : ℕ) :
    ∀ (x : M) (v w : TensorRSSpace 0 k I x),
      tensorRSRiemannianInnerCLM g 0 k x (metricTensorFormCurvaturePotential g k x v) w =
        tensorRSRiemannianInnerCLM g 0 k x v (metricTensorFormCurvaturePotential g k x w) :=
  homTensorRSField_pointwise_symmetric_of_integrated g k (metricTensorFormCurvaturePotential g k)
    (metricTensorFormCurvaturePotential_integrated_symmetric g k)

end IndexTheory.Analysis
