import IndexTheory.Analysis.OneFormCurvatureResolvent
import IndexTheory.Analysis.SmoothFormAlternatingL2
import IndexTheory.Analysis.SmoothFormL2Pairing
import IndexTheory.Analysis.HilbertBasisDiagonalOperator
import IndexTheory.Analysis.InverseResolventSelfAdjoint
import IndexTheory.Connection.CovariantTensorLaplacianBridge
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Basic
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.CovariantTensor.Lowering
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# Smooth eigenforms of the one-form Hodge Laplacian

The tensor Bochner formula `Δ₁ = ∇*∇ + Ric` for one-forms, the identification of the
shifted curvature resolvent as the inverse of `Δ₁ + c` on smooth one-forms, finite
dimensionality of the eigenspaces of `Δ₁`, and the equivalence between smooth
eigenspaces and resolvent eigenspaces.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators

namespace IndexTheory

section TensorBochnerVars
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]


section TensorBochner
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
variable [I.Boundaryless]

/-- **Bochner–Weitzenböck formula for one-forms (tensor form):** the covariant tensor of
`Δ₁ α` is `-∇*∇ α + Ric·α`. -/
theorem metricHodgeLaplacianOneForm_weitzenbock
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (metricHodgeLaplacianOneForm g o α) =
      Add.add (α := Tensor0SField (I := I) (M := M) (n := ∞) 1)
        (-roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α))
        (AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) (smoothOneFormRicciPotential g α)) := by
  apply DFunLike.ext _ _
  intro x
  obtain ⟨b, hON⟩ := exists_orthonormal_basis g x
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => b)
  intro slots
  have hslots : (fun i : Fin 1 => b (slots i)) = ![b (slots 0)] := by
    funext i
    fin_cases i
    rfl
  change metricHodgeLaplacianOneForm g o α x (fun i => b (slots i)) =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection
      (IB := I) (F := E) (E := (TangentSpace I : M → Type _)) α) x
        (fun i => b (slots i))) +
      smoothOneFormRicciPotential g α x (fun i => b (slots i))
  rw [hslots, metricHodgeLaplacianOneForm_weitzenbock_apply g o α x b hON,
    sum_curvatureAction_oneForm_basis g x b hON, smoothOneFormRicciPotential_apply,
    oneFormRicciPotential_apply, oneFormRicciFun_apply_orthonormal g x b hON]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have h := metricRicciAt_symm g x (b (slots 0)) (b p)
  have h2 (u w : TangentSpace I x) : vec2 u w = ![u, w] := by
    funext z
    fin_cases z <;> rfl
  simp only [h2] at h
  rw [h]
  rfl

end TensorBochner

end TensorBochnerVars

open Analysis

section PortSmoothCoreHodgeLaplacian
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [I.Boundaryless] in
private theorem smoothFormToTensor_toTensorRSField_K1SmoothCoreHodgeLaplacian
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) :
    (smoothFormToTensor g α).toSection =
      (show Tensor0SField (I := I) (M := M) (n := ∞) k from
        AlternatingSection.toMultilinearSection (IB := I) (F := E)
          (E := (TangentSpace I : M → Type _)) α).toTensorRSField ∞ := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  change MixedSection.eval₀ (F := E) (E := TangentSpace I) x D •
      (α x).toContinuousMultilinearMap =
    tensor0SSpaceEvalScalar (I := I) x D • (α x).toContinuousMultilinearMap
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]

private theorem rawTensorConnLapSmooth_smoothFormToTensor_K1SmoothCoreHodgeLaplacian
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    rawTensorConnLapSmooth g 0 1 (smoothFormToTensor g α) =
      smoothFormToTensor g
        (smoothOneFormRicciPotential g α - metricHodgeLaplacianOneForm g o α) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, smoothFormToTensor_toTensorRSField_K1SmoothCoreHodgeLaplacian,
    rawTensorConnLap_toRS0_eq_roughLap0SField]
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  have hw := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) 1 => T x v)
    (metricHodgeLaplacianOneForm_weitzenbock g o α)
  change metricHodgeLaplacianOneForm g o α x v =
    -(roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x v) +
        smoothOneFormRicciPotential g α x v at hw
  change tensor0SSpaceEvalScalar (I := I) x D *
      (roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x v) =
    MixedSection.eval₀ (F := E) (E := TangentSpace I) x D *
      (smoothOneFormRicciPotential g α x v + (-1 : ℝ) *
        metricHodgeLaplacianOneForm g o α x v)
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]
  have hD : D Fin.elim0 = D 0 := congrArg D (Subsingleton.elim _ _)
  rw [hD]
  congr 1
  linarith

private theorem smoothTensorH1_inner_eq_integral_K1SmoothCoreHodgeLaplacian
    (g : SmoothRiemannianMetric I M) {s : ℕ} (T v : SmoothCcTensor g 0 s) :
    ⟪((⟨T⟩ : SmoothCcTensorH1 g 0 s) : TensorH1Compl g 0 s),
      ((⟨v⟩ : SmoothCcTensorH1 g 0 s) : TensorH1Compl g 0 s)⟫_ℝ =
    ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ +
      ∫ x, tensorCovDerivPointwiseInner g 0 s T v x
        ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure I M g) := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensorH1.inner_def, tensorH1Inner_def]
  rw [show tensorL2Inner g 0 s
      (⟨T⟩ : SmoothCcTensorH1 g 0 s).toCcTensor.toFun
      (⟨v⟩ : SmoothCcTensorH1 g 0 s).toCcTensor.toFun =
        ⟪(T : TensorL2 0 s g), (v : TensorL2 0 s g)⟫_ℝ by
    rw [UniformSpace.Completion.inner_coe]
    exact (SmoothCcTensor.inner_def _ _).symm]

private theorem smoothTensorH1_inner_eq_K1SmoothCoreHodgeLaplacian
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (T v : SmoothCcTensor g 0 1) :
    ⟪((⟨T⟩ : SmoothCcTensorH1 g 0 1) : TensorH1Compl g 0 1),
      ((⟨v⟩ : SmoothCcTensorH1 g 0 1) : TensorH1Compl g 0 1)⟫_ℝ =
    ⟪(T : TensorL2 0 1 g), (v : TensorL2 0 1 g)⟫_ℝ -
      ⟪(rawTensorConnLapSmooth g 0 1 T : TensorL2 0 1 g), (v : TensorL2 0 1 g)⟫_ℝ := by
  rw [smoothTensorH1_inner_eq_integral_K1SmoothCoreHodgeLaplacian,
    ← tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner,
    tensorL2Inner_covGrad_eq_neg_tensorL2Inner_rawConnLap g 1 (loweringIntertwiner g 1)]
  rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  rfl

/-- On the smooth core, the actual Hodge Laplacian represents the tensor H¹
form minus its L² mass term plus the canonical curvature potential. -/
theorem metricHodgeLaplacianOneForm_tensorH1_pairing
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) (v : TensorH1Compl g 0 1) :
    ⟪(smoothFormToTensor g (metricHodgeLaplacianOneForm g o α) : TensorL2 0 1 g),
      TensorH1ComplToTensorL2 g 0 1 v⟫_ℝ =
    ⟪((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 1) : TensorH1Compl g 0 1), v⟫_ℝ -
      ⟪(smoothFormToTensor g α : TensorL2 0 1 g), TensorH1ComplToTensorL2 g 0 1 v⟫_ℝ +
      ⟪tensorL2OneFormCurvaturePotential g (smoothFormToTensor g α : TensorL2 0 1 g),
        TensorH1ComplToTensorL2 g 0 1 v⟫_ℝ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      (continuous_const.inner (TensorH1ComplToTensorL2 g 0 1).continuous)
      (((continuous_const.inner continuous_id).sub
        (continuous_const.inner (TensorH1ComplToTensorL2 g 0 1).continuous)).add
        (continuous_const.inner (TensorH1ComplToTensorL2 g 0 1).continuous))
  | ih S =>
    have h := smoothTensorH1_inner_eq_K1SmoothCoreHodgeLaplacian g (smoothFormToTensor g α) S.toCcTensor
    rw [rawTensorConnLapSmooth_smoothFormToTensor_K1SmoothCoreHodgeLaplacian g o α,
      map_sub, UniformSpace.Completion.coe_sub, inner_sub_left] at h
    rw [tensorL2OneFormCurvaturePotential_smoothFormToTensor]
    rw [← smoothToTensorH1Compl_apply g 0 1 S,
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe, smoothToTensorH1Compl_apply]
    linarith

/-- The shifted variational resolvent inverts the actual differential Hodge
Laplacian, with its canonical coercive shift, on every smooth one-form. -/
theorem oneFormCurvatureShiftedResolvent_smoothForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    oneFormCurvatureShiftedResolvent g
      (smoothFormToAlternatingL2 g 1
        (metricHodgeLaplacianOneForm g o α +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • α)) =
      smoothFormToAlternatingL2 g 1 α := by
  let S : SmoothCcTensorH1 g 0 1 := ⟨smoothFormToTensor g α⟩
  let u : (tensorH1AlternatingProjection g 1).range :=
    ⟨(S : TensorH1Compl g 0 1), ⟨(S : TensorH1Compl g 0 1), by
      change tensorH1AlternatingProjection g 1 (S : TensorH1Compl g 0 1) =
        (S : TensorH1Compl g 0 1)
      rw [tensorH1AlternatingProjection_coe]
      apply congrArg (fun T : SmoothCcTensorH1 g 0 1 => (T : TensorH1Compl g 0 1))
      apply SmoothCcTensorH1.ext
      exact (smoothAlternatingH1Projection_toCcTensor g 1 S).trans
        (smoothAlternatingProjection_smoothFormToTensor g 1 α)⟩⟩
  have hj : TensorH1ComplToTensorL2 g 0 1 (S : TensorH1Compl g 0 1) =
      (smoothFormToTensor g α : TensorL2 0 1 g) :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 1 S
  have hu : u = oneFormCurvatureShiftedSolution g
      (smoothFormToAlternatingL2 g 1
        (metricHodgeLaplacianOneForm g o α +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • α)) := by
    apply oneFormCurvatureShiftedSolution_unique
    intro v
    have h := metricHodgeLaplacianOneForm_tensorH1_pairing g o α
      (v : TensorH1Compl g 0 1)
    change ⟪(S : TensorH1Compl g 0 1), (v : TensorH1Compl g 0 1)⟫_ℝ +
        ⟪tensorL2OneFormCurvaturePotential g
          (TensorH1ComplToTensorL2 g 0 1 (S : TensorH1Compl g 0 1)),
          TensorH1ComplToTensorL2 g 0 1 (v : TensorH1Compl g 0 1)⟫_ℝ +
        ‖alternatingL2OneFormCurvaturePotential g‖ *
          ⟪TensorH1ComplToTensorL2 g 0 1 (S : TensorH1Compl g 0 1),
            TensorH1ComplToTensorL2 g 0 1 (v : TensorH1Compl g 0 1)⟫_ℝ =
      ⟪(smoothFormToTensor g
        (metricHodgeLaplacianOneForm g o α +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • α) : TensorL2 0 1 g),
        TensorH1ComplToTensorL2 g 0 1 (v : TensorH1Compl g 0 1)⟫_ℝ
    rw [hj]
    simp only [map_add, map_smul, UniformSpace.Completion.coe_add,
      UniformSpace.Completion.coe_smul, inner_add_left, inner_smul_left, conj_trivial]
    linarith
  rw [oneFormCurvatureShiftedResolvent, ContinuousLinearMap.comp_apply, ← hu]
  apply Subtype.ext
  exact hj

end PortSmoothCoreHodgeLaplacian


section PortOneFormCurvatureEigenformRegularity
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

/-- Every completed resolvent eigenvector has an actual smooth differential
Hodge eigenform representative, with both its L² value and eigenvalue fixed. -/
theorem exists_smooth_hodge_eigenform_of_resolvent_eigenvector1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (f : (tensorL2AlternatingProjection g 1).range) (μ : ℝ)
    (hf : oneFormCurvatureShiftedResolvent g f = μ • f) :
    ∃ α : DifferentialForm I M 1,
      smoothFormToAlternatingL2 g 1 α = f ∧
      metricHodgeLaplacianOneForm g o α =
        (μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) • α := by
  by_cases hμ : μ = 0
  · have hf0 : f = 0 := (oneFormCurvatureShiftedResolvent_injective g)
      (by simpa only [hμ, zero_smul, map_zero] using hf)
    exact ⟨0, by rw [map_zero, hf0], by rw [map_zero, smul_zero]⟩
  obtain ⟨α, hα⟩ := exists_smooth_oneFormCurvatureShiftedResolvent_eigenvector g f μ hf
  refine ⟨α, hα, ?_⟩
  have hR : smoothFormToAlternatingL2 g 1
      (metricHodgeLaplacianOneForm g o α +
        (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • α) = μ⁻¹ • f := by
    apply oneFormCurvatureShiftedResolvent_injective g
    rw [oneFormCurvatureShiftedResolvent_smoothForm g o α, hα,
      map_smul, hf, smul_smul, inv_mul_cancel₀ hμ, one_smul]
  have hA : metricHodgeLaplacianOneForm g o α +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • α = μ⁻¹ • α := by
    apply smoothFormToAlternatingL2_injective g 1
    rw [map_smul, hα]
    exact hR
  rw [sub_smul]
  exact eq_sub_of_add_eq hA

end PortOneFormCurvatureEigenformRegularity


section PortHodgeLaplacianOneFormEigenspaces
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff
open IndexTheory.Analysis


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- Every eigenspace of the actual smooth Hodge Laplacian on one-forms of a
closed oriented four-manifold has finite dimension. -/
theorem metricHodgeLaplacianOneForm_eigenspace_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (ν : ℝ) :
    FiniteDimensional ℝ (eigenspace (metricHodgeLaplacianOneForm g o) ν) := by
  let c : ℝ := ‖alternatingL2OneFormCurvaturePotential g‖ + 1
  by_cases hc : ν + c = 0
  · have hz : eigenspace (metricHodgeLaplacianOneForm g o) ν = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro α hα
      change α = 0
      apply smoothFormToAlternatingL2_injective g 1
      have h := oneFormCurvatureShiftedResolvent_smoothForm g o α
      rw [mem_eigenspace_iff.mp hα, ← add_smul] at h
      change oneFormCurvatureShiftedResolvent g
        (smoothFormToAlternatingL2 g 1 ((ν + c) • α)) = _ at h
      rw [hc, zero_smul, map_zero, map_zero] at h
      exact h.symm.trans (map_zero _).symm
    rw [hz]
    infer_instance
  · have heig (α : eigenspace (metricHodgeLaplacianOneForm g o) ν) :
        smoothFormToAlternatingL2 g 1 α ∈
          eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap (ν + c)⁻¹ := by
      apply mem_eigenspace_iff.mpr
      have h := oneFormCurvatureShiftedResolvent_smoothForm g o α
      rw [mem_eigenspace_iff.mp α.property, ← add_smul, map_smul, map_smul] at h
      calc
        oneFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 1 α) =
            (ν + c)⁻¹ • ((ν + c) • oneFormCurvatureShiftedResolvent g
              (smoothFormToAlternatingL2 g 1 α)) := (inv_smul_smul₀ hc _).symm
        _ = (ν + c)⁻¹ • smoothFormToAlternatingL2 g 1 α :=
          congrArg (fun u => (ν + c)⁻¹ • u) h
    let J : eigenspace (metricHodgeLaplacianOneForm g o) ν →ₗ[ℝ]
        eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap (ν + c)⁻¹ :=
      ((smoothFormToAlternatingL2 g 1).comp
        (eigenspace (metricHodgeLaplacianOneForm g o) ν).subtype).codRestrict _ heig
    let : FiniteDimensional ℝ
        (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap (ν + c)⁻¹) :=
      oneFormCurvatureShiftedResolvent_eigenspace_finiteDimensional g _
    apply FiniteDimensional.of_injective J
    intro α β h
    apply Subtype.ext
    exact smoothFormToAlternatingL2_injective g 1 (congrArg Subtype.val h)

/-- The space of actual smooth harmonic one-forms on a closed oriented
four-manifold has finite dimension. -/
theorem metricHodgeLaplacianOneForm_ker_finiteDimensional
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    FiniteDimensional ℝ (metricHodgeLaplacianOneForm g o).ker := by
  rw [← Module.End.eigenspace_zero (metricHodgeLaplacianOneForm g o)]
  exact metricHodgeLaplacianOneForm_eigenspace_finiteDimensional g o 0

end PortHodgeLaplacianOneFormEigenspaces


section PortOneFormResolventEigenspaceEquiv
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

private theorem smooth_eigenform_resolvent_K1TwoFormResolventEigenspaceEquiv
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0)
    (α : eigenspace (metricHodgeLaplacianOneForm g o)
      (μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))) :
    smoothFormToAlternatingL2 g 1 α ∈
      eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ := by
  apply mem_eigenspace_iff.mpr
  have h := oneFormCurvatureShiftedResolvent_smoothForm g o α
  rw [mem_eigenspace_iff.mp α.property, ← add_smul, sub_add_cancel,
    map_smul, map_smul] at h
  calc
    oneFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 1 α) =
        μ • (μ⁻¹ • oneFormCurvatureShiftedResolvent g
          (smoothFormToAlternatingL2 g 1 α)) := by
      rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
    _ = μ • smoothFormToAlternatingL2 g 1 α := congrArg (fun u => μ • u) h

/-- The canonical L² inclusion identifies the smooth differential eigenspace
with the corresponding eigenspace of the actual completed curvature resolvent. -/
def hodgeOneFormResolventEigenspaceEquiv
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0) :
    eigenspace (metricHodgeLaplacianOneForm g o)
      (μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) ≃ₗ[ℝ]
      eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ := by
  let J := ((smoothFormToAlternatingL2 g 1).comp
    (eigenspace (metricHodgeLaplacianOneForm g o)
      (μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))).subtype).codRestrict _
        (smooth_eigenform_resolvent_K1TwoFormResolventEigenspaceEquiv g o hμ)
  refine LinearEquiv.ofBijective J ⟨?_, ?_⟩
  · intro α β h
    apply Subtype.ext
    exact smoothFormToAlternatingL2_injective g 1 (congrArg Subtype.val h)
  · intro f
    obtain ⟨α, hα, he⟩ := exists_smooth_hodge_eigenform_of_resolvent_eigenvector1 g o
      f μ (mem_eigenspace_iff.mp f.property)
    refine ⟨⟨α, mem_eigenspace_iff.mpr he⟩, ?_⟩
    exact Subtype.ext hα

/-- The forward eigenspace equivalence is the original smooth-to-L² map. -/
@[simp] theorem hodgeOneFormResolventEigenspaceEquiv_apply_coe
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0)
    (α : eigenspace (metricHodgeLaplacianOneForm g o)
      (μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1))) :
    (hodgeOneFormResolventEigenspaceEquiv g o hμ α :
      (tensorL2AlternatingProjection g 1).range) = smoothFormToAlternatingL2 g 1 α := rfl

/-- The inverse returns a smooth eigenform representing the original completed
vector, rather than an unrelated smooth eigenvector. -/
@[simp] theorem hodgeOneFormResolventEigenspaceEquiv_symm_toL2
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ ≠ 0)
    (f : eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ) :
    smoothFormToAlternatingL2 g 1
      ((hodgeOneFormResolventEigenspaceEquiv g o hμ).symm f) = f := by
  exact congrArg Subtype.val
    ((hodgeOneFormResolventEigenspaceEquiv g o hμ).apply_symm_apply f)

end PortOneFormResolventEigenspaceEquiv


section PortHodgeSobolevEnergy
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff RealInnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual unshifted Hodge energy is nonnegative on the completed
alternating H¹ space. -/
theorem alternatingTensorH1_hodgeEnergy_nonneg1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : (tensorH1AlternatingProjection g 1).range) :
    0 ≤ ⟪u, u⟫ - ⟪alternatingTensorInclusion g 1 u, alternatingTensorInclusion g 1 u⟫ +
      ⟪alternatingL2OneFormCurvaturePotential g (alternatingTensorInclusion g 1 u),
        alternatingTensorInclusion g 1 u⟫ := by
  let J := TensorH1ComplToTensorL2 g 0 1
  let W := tensorL2OneFormCurvaturePotential g
  let Q : TensorH1Compl g 0 1 → ℝ := fun v =>
    ⟪v, v⟫ - ⟪J v, J v⟫ + ⟪W (J v), J v⟫
  have hQ : Continuous Q :=
    ((continuous_id.inner continuous_id).sub (J.continuous.inner J.continuous)).add
      ((W.continuous.comp J.continuous).inner J.continuous)
  have hs : IsClosed {v | 0 ≤ Q v} := isClosed_le continuous_const hQ
  have hcore : Set.range (fun α : DifferentialForm I M 1 =>
      ((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 1) : TensorH1Compl g 0 1)) ⊆
      {v | 0 ≤ Q v} := by
    rintro _ ⟨α, rfl⟩
    let S : SmoothCcTensorH1 g 0 1 := ⟨smoothFormToTensor g α⟩
    have hj : J (S : TensorH1Compl g 0 1) =
        (smoothFormToTensor g α : TensorL2 0 1 g) :=
      TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 1 S
    have hp := metricHodgeLaplacianOneForm_tensorH1_pairing g o α
      (S : TensorH1Compl g 0 1)
    rw [hj, smoothFormToTensor_inner, metricHodgeLaplacianOneForm_pairing] at hp
    change 0 ≤ Q (S : TensorH1Compl g 0 1)
    dsimp only [Q]
    rw [hj]
    rw [← hp]
    exact mul_nonneg (by positivity) (add_nonneg
      (metricFormL2Inner_self_nonneg g _) (metricFormL2Inner_self_nonneg g _))
  have hu : (u : TensorH1Compl g 0 1) ∈ closure (Set.range
      fun α : DifferentialForm I M 1 =>
        ((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 1) : TensorH1Compl g 0 1)) := by
    rw [← tensorH1AlternatingProjection_range]
    exact u.property
  exact closure_minimal hcore hs hu

/-- The geometric Hodge energy gives the sharp shifted-resolvent quadratic
bound, with the same canonical shift and actual alternating L² solution. -/
theorem oneFormCurvatureShiftedResolvent_hodge_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (f : (tensorL2AlternatingProjection g 1).range) :
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1) *
      ⟪oneFormCurvatureShiftedResolvent g f, oneFormCurvatureShiftedResolvent g f⟫ ≤
      ⟪f, oneFormCurvatureShiftedResolvent g f⟫ := by
  have h := oneFormCurvatureShiftedSolution_spec g f (oneFormCurvatureShiftedSolution g f)
  have he := alternatingTensorH1_hodgeEnergy_nonneg1 g o (oneFormCurvatureShiftedSolution g f)
  change (‖alternatingL2OneFormCurvaturePotential g‖ + 1) *
      ⟪alternatingTensorInclusion g 1 (oneFormCurvatureShiftedSolution g f),
        alternatingTensorInclusion g 1 (oneFormCurvatureShiftedSolution g f)⟫ ≤ _
  change _ ≤ ⟪f, alternatingTensorInclusion g 1 (oneFormCurvatureShiftedSolution g f)⟫
  nlinarith

/-- The inverse-resolvent eigenvalue, after removing the actual coercive
shift, is nonnegative. The proof uses completed Hodge energy, so it does not
require a smooth representative of the eigenvector. -/
theorem oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : HasEigenvalue (oneFormCurvatureShiftedResolvent g).toLinearMap μ) :
    0 ≤ μ⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) := by
  obtain ⟨f, hf⟩ := hμ.exists_hasEigenvector
  have hn : 0 < ⟪f, f⟫ := real_inner_self_pos.mpr hf.2
  change 0 < ⟪(f : TensorL2 0 1 g), (f : TensorL2 0 1 g)⟫ at hn
  have he : oneFormCurvatureShiftedResolvent g f = μ • f := hf.apply_eq_smul
  have hnonneg := oneFormCurvatureShiftedResolvent_inner_nonneg g f
  rw [he] at hnonneg
  change 0 ≤ ⟪(f : TensorL2 0 1 g), μ • (f : TensorL2 0 1 g)⟫ at hnonneg
  rw [real_inner_smul_right] at hnonneg
  have hμnonneg : 0 ≤ μ := nonneg_of_mul_nonneg_left hnonneg hn
  have hμne : μ ≠ 0 := by
    intro hz
    have hfzero : oneFormCurvatureShiftedResolvent g f = 0 := by
      rw [he, hz, zero_smul]
    exact hf.2 ((oneFormCurvatureShiftedResolvent_injective g)
      (hfzero.trans (map_zero _).symm))
  have hμpos : 0 < μ := lt_of_le_of_ne hμnonneg hμne.symm
  have hb := oneFormCurvatureShiftedResolvent_hodge_bound g o f
  rw [he] at hb
  change (‖alternatingL2OneFormCurvaturePotential g‖ + 1) *
    ⟪μ • (f : TensorL2 0 1 g), μ • (f : TensorL2 0 1 g)⟫ ≤
      ⟪(f : TensorL2 0 1 g), μ • (f : TensorL2 0 1 g)⟫ at hb
  rw [real_inner_smul_left, real_inner_smul_right] at hb
  have hc : (‖alternatingL2OneFormCurvaturePotential g‖ + 1) * μ ≤ 1 := by
    apply (mul_le_mul_iff_left₀ (mul_pos hμpos hn)).mp
    nlinarith [hb]
  apply sub_nonneg.mpr
  simpa only [one_div] using (le_div_iff₀ hμpos).mpr hc

end PortHodgeSobolevEnergy


section PortOneFormCurvatureSpectralAction
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M)

/-- The actual shifted resolvent has its expected coefficient action on arbitrary L² forms. -/
theorem oneFormCurvatureShiftedResolvent_repr_apply
    (f : (tensorL2AlternatingProjection g 1).range)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (oneFormCurvatureShiftedResolventEigenbasis g).repr
        (oneFormCurvatureShiftedResolvent g f) i =
      (i.1 : ℝ) * (oneFormCurvatureShiftedResolventEigenbasis g).repr f i := by
  exact (oneFormCurvatureShiftedResolventEigenbasis g).repr_apply_of_isSymmetric
    (oneFormCurvatureShiftedResolvent g)
    (oneFormCurvatureShiftedResolvent_isSelfAdjoint g).isSymmetric
    (fun j => (j.1 : ℝ)) (oneFormCurvatureShiftedResolventEigenbasis_apply g) f i

end PortOneFormCurvatureSpectralAction


section PortHodgeLaplacianEigenvalue
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- Every eigenvalue of the actual smooth one-form Hodge Laplacian on a closed
oriented four-manifold is nonnegative, by its geometric energy identity. -/
theorem metricHodgeLaplacianOneForm_eigenvalue_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (metricHodgeLaplacianOneForm g o) μ) : 0 ≤ μ := by
  obtain ⟨α, hα⟩ := hμ.exists_hasEigenvector
  have hpos : 0 < metricFormL2Inner g α α := by
    apply lt_of_le_of_ne (metricFormL2Inner_self_nonneg g α)
    intro h
    exact hα.2 ((metricFormL2Inner_self_eq_zero g α).mp h.symm)
  have h := metricHodgeLaplacianOneForm_pairing g o α α
  rw [hα.apply_eq_smul, metricFormL2Inner_smul_left] at h
  have hd := metricFormL2Inner_self_nonneg g (DifferentialForm.exteriorDerivative α)
  have hδ := metricFormL2Inner_self_nonneg g (metricCodifferentialOneForm g o α)
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ μ * metricFormL2Inner g α α) hpos

/-- Negative real numbers have zero smooth Hodge eigenspace. -/
theorem metricHodgeLaplacianOneForm_eigenspace_eq_bot_of_neg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ : ℝ} (hμ : μ < 0) : eigenspace (metricHodgeLaplacianOneForm g o) μ = ⊥ := by
  by_contra h
  exact (not_le_of_gt hμ) (metricHodgeLaplacianOneForm_eigenvalue_nonneg g o h)

/-- Distinct eigenspaces of the actual Hodge Laplacian are orthogonal for the
canonical integrated exterior metric. -/
theorem metricHodgeLaplacianOneForm_eigenspaces_orthogonal
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {μ ν : ℝ} (hne : μ ≠ ν) (α β : DifferentialForm I M 1)
    (hα : α ∈ eigenspace (metricHodgeLaplacianOneForm g o) μ)
    (hβ : β ∈ eigenspace (metricHodgeLaplacianOneForm g o) ν) :
    metricFormL2Inner g α β = 0 := by
  have h := metricHodgeLaplacianOneForm_symmetric g o α β
  rw [mem_eigenspace_iff.mp hα, mem_eigenspace_iff.mp hβ,
    metricFormL2Inner_smul_left, metricFormL2Inner_smul_right] at h
  have he : (μ - ν) * metricFormL2Inner g α β = 0 := by linarith
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)

end PortHodgeLaplacianEigenvalue


section PortHodgeLaplacianOneFormL2
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff RealInnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- The actual one-form Hodge operator on its resolvent domain in alternating L². -/
def hodgeLaplacianOneFormL2 (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 1).range →ₗ.[ℝ]
      (tensorL2AlternatingProjection g 1).range :=
  (-(‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
    (LinearMap.id : (tensorL2AlternatingProjection g 1).range →ₗ[ℝ]
      (tensorL2AlternatingProjection g 1).range)) +ᵥ
    ((oneFormCurvatureShiftedResolvent g).toLinearMap.toPMap ⊤).inverse

/-- The operator domain is exactly the actual resolvent range. -/
@[simp] theorem hodgeLaplacianOneFormL2_domain (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianOneFormL2 g).domain = (oneFormCurvatureShiftedResolvent g).range := by
  rw [hodgeLaplacianOneFormL2, LinearPMap.vadd_domain, LinearPMap.inverse_domain]
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩

/-- Inverting the actual shifted resolvent gives the unshifted operator action. -/
theorem hodgeLaplacianOneFormL2_apply_resolvent (g : SmoothRiemannianMetric I M)
    (f : (tensorL2AlternatingProjection g 1).range) :
    hodgeLaplacianOneFormL2 g
        ⟨oneFormCurvatureShiftedResolvent g f,
          by rw [hodgeLaplacianOneFormL2_domain]; exact ⟨f, rfl⟩⟩ =
      f - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
        oneFormCurvatureShiftedResolvent g f := by
  let R := oneFormCurvatureShiftedResolvent g
  have hker : (R.toLinearMap.toPMap ⊤).ker = ⊥ := by
    rw [LinearMap.toPMap_ker,
      LinearMap.ker_eq_bot.mpr (oneFormCurvatureShiftedResolvent_injective g), inf_bot_eq]
  have hInv (hx : R f ∈ (R.toLinearMap.toPMap ⊤).inverse.domain) :
      (R.toLinearMap.toPMap ⊤).inverse ⟨R f, hx⟩ = f :=
    LinearPMap.inverse_apply_eq hker (x := ⟨f, Submodule.mem_top⟩) rfl
  have hx : R f ∈ (R.toLinearMap.toPMap ⊤).inverse.domain := by
    rw [LinearPMap.inverse_domain]
    exact ⟨⟨f, Submodule.mem_top⟩, rfl⟩
  change -(‖alternatingL2OneFormCurvaturePotential g‖ + 1) • R f +
    (R.toLinearMap.toPMap ⊤).inverse ⟨R f, hx⟩ =
      f - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • R f
  calc
    _ = -(‖alternatingL2OneFormCurvaturePotential g‖ + 1) • R f + f :=
      congrArg (fun v => -(‖alternatingL2OneFormCurvaturePotential g‖ + 1) • R f + v)
        (hInv hx)
    _ = _ := by rw [neg_smul, sub_eq_add_neg, add_comm]

/-- The shifted operator has the actual resolvent as a left inverse on its domain. -/
theorem oneFormCurvatureShiftedResolvent_hodgeLaplacianOneFormL2
    (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianOneFormL2 g).domain) :
    oneFormCurvatureShiftedResolvent g
        (hodgeLaplacianOneFormL2 g u +
          (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
            (u : (tensorL2AlternatingProjection g 1).range)) = u := by
  obtain ⟨f, hf⟩ := (show (u : (tensorL2AlternatingProjection g 1).range) ∈
      (oneFormCurvatureShiftedResolvent g).range by
    rw [← hodgeLaplacianOneFormL2_domain]; exact u.property)
  have hu : u = ⟨oneFormCurvatureShiftedResolvent g f,
      by rw [hodgeLaplacianOneFormL2_domain]; exact ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  rw [hu, hodgeLaplacianOneFormL2_apply_resolvent]
  change oneFormCurvatureShiftedResolvent g
    (f - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
      oneFormCurvatureShiftedResolvent g f +
      (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
        oneFormCurvatureShiftedResolvent g f) = oneFormCurvatureShiftedResolvent g f
  rw [sub_add_cancel]

/-- The actual L² Hodge realization equals its densely defined adjoint. -/
theorem hodgeLaplacianOneFormL2_isSelfAdjoint (g : SmoothRiemannianMetric I M) :
    IsSelfAdjoint (hodgeLaplacianOneFormL2 g) :=
  isSelfAdjoint_vadd_inverse (oneFormCurvatureShiftedResolvent g)
    (oneFormCurvatureShiftedResolvent_isSelfAdjoint g)
    (oneFormCurvatureShiftedResolvent_injective g)
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1)

/-- The resolvent domain is dense in the actual alternating L² space. -/
theorem hodgeLaplacianOneFormL2_dense_domain (g : SmoothRiemannianMetric I M) :
    Dense ((hodgeLaplacianOneFormL2 g).domain :
      Set (tensorL2AlternatingProjection g 1).range) :=
  (hodgeLaplacianOneFormL2_isSelfAdjoint g).dense_domain

/-- The graph of the actual Hodge realization is closed. -/
theorem hodgeLaplacianOneFormL2_isClosed (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianOneFormL2 g).IsClosed :=
  (hodgeLaplacianOneFormL2_isSelfAdjoint g).isClosed

/-- Every actual smooth one-form belongs to the operator domain. -/
theorem smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    smoothFormToAlternatingL2 g 1 α ∈ (hodgeLaplacianOneFormL2 g).domain := by
  rw [hodgeLaplacianOneFormL2_domain]
  exact ⟨smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o α +
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • α),
    oneFormCurvatureShiftedResolvent_smoothForm g o α⟩

/-- On actual smooth forms the realization is the differential Hodge Laplacian. -/
theorem hodgeLaplacianOneFormL2_smoothFormToAlternatingL2
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 1) :
    hodgeLaplacianOneFormL2 g
        ⟨smoothFormToAlternatingL2 g 1 α,
          smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain g o α⟩ =
      smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o α) := by
  let f := smoothFormToAlternatingL2 g 1 (metricHodgeLaplacianOneForm g o α +
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1) • α)
  have hcore : oneFormCurvatureShiftedResolvent g f = smoothFormToAlternatingL2 g 1 α :=
    oneFormCurvatureShiftedResolvent_smoothForm g o α
  have h := hodgeLaplacianOneFormL2_apply_resolvent g f
  have harg :
      (⟨oneFormCurvatureShiftedResolvent g f,
        by rw [hodgeLaplacianOneFormL2_domain]; exact ⟨f, rfl⟩⟩ :
          (hodgeLaplacianOneFormL2 g).domain) =
      ⟨smoothFormToAlternatingL2 g 1 α,
        smoothFormToAlternatingL2_mem_hodgeLaplacianOneFormL2_domain g o α⟩ :=
    Subtype.ext hcore
  rw [harg, hcore] at h
  rw [h]
  simp only [f, map_add, map_smul, add_sub_cancel_right]

/-- The actual completed Hodge energy is nonnegative on the full operator domain. -/
theorem hodgeLaplacianOneFormL2_inner_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : (hodgeLaplacianOneFormL2 g).domain) :
    0 ≤ ⟪hodgeLaplacianOneFormL2 g u, (u : (tensorL2AlternatingProjection g 1).range)⟫ := by
  obtain ⟨f, hf⟩ := (show (u : (tensorL2AlternatingProjection g 1).range) ∈
      (oneFormCurvatureShiftedResolvent g).range by
    rw [← hodgeLaplacianOneFormL2_domain]; exact u.property)
  have hu : u = ⟨oneFormCurvatureShiftedResolvent g f,
      by rw [hodgeLaplacianOneFormL2_domain]; exact ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  rw [hu, hodgeLaplacianOneFormL2_apply_resolvent]
  change 0 ≤ ⟪(f : TensorL2 0 1 g) -
    (‖alternatingL2OneFormCurvaturePotential g‖ + 1) •
      (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g),
    (oneFormCurvatureShiftedResolvent g f : TensorL2 0 1 g)⟫
  rw [inner_sub_left, real_inner_smul_left]
  exact sub_nonneg.mpr (oneFormCurvatureShiftedResolvent_hodge_bound g o f)

end PortHodgeLaplacianOneFormL2


section PortSmoothOneFormEigenbasis
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

/-- The unique smooth one-form representing a vector of the actual completed
resolvent Hilbert basis. It retains the original tensor L² normalization. -/
def hodgeOneFormEigenform
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    DifferentialForm I M 1 :=
  ((hodgeOneFormResolventEigenspaceEquiv g o
    (ne_of_gt (oneFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))).symm
      ⟨oneFormCurvatureShiftedResolventEigenbasis g i,
        mem_eigenspace_iff.mpr (oneFormCurvatureShiftedResolventEigenbasis_apply g i)⟩ :
          DifferentialForm I M 1)

/-- Smooth realization preserves the original completed basis vector. -/
@[simp] theorem hodgeOneFormEigenform_toL2
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    smoothFormToAlternatingL2 g 1 (hodgeOneFormEigenform g o i) =
      oneFormCurvatureShiftedResolventEigenbasis g i :=
  hodgeOneFormResolventEigenspaceEquiv_symm_toL2 g o _ _

/-- These representatives solve the actual differential Hodge eigen-equation. -/
theorem metricHodgeLaplacianOneForm_eigenform
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    metricHodgeLaplacianOneForm g o (hodgeOneFormEigenform g o i) =
      ((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) •
        hodgeOneFormEigenform g o i :=
  mem_eigenspace_iff.mp
    ((hodgeOneFormResolventEigenspaceEquiv g o
      (ne_of_gt (oneFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))).symm
        ⟨oneFormCurvatureShiftedResolventEigenbasis g i,
          mem_eigenspace_iff.mpr (oneFormCurvatureShiftedResolventEigenbasis_apply g i)⟩).property

/-- The tensor/exterior normalization factor in degree two is explicit:
twice the exterior L² pairing is the Kronecker pairing of the original basis. -/
theorem metricFormL2Inner_hodgeOneFormEigenform
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (i j : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    metricFormL2Inner g (hodgeOneFormEigenform g o i) (hodgeOneFormEigenform g o j) =
      if i = j then 1 else 0 := by
  classical
  have h := smoothFormToAlternatingL2_inner g (hodgeOneFormEigenform g o i)
    (hodgeOneFormEigenform g o j)
  rw [hodgeOneFormEigenform_toL2, hodgeOneFormEigenform_toL2] at h
  calc
    _ = ⟪oneFormCurvatureShiftedResolventEigenbasis g i,
        oneFormCurvatureShiftedResolventEigenbasis g j⟫_ℝ := by simpa using h.symm
    _ = _ := orthonormal_iff_ite.mp (oneFormCurvatureShiftedResolventEigenbasis g).orthonormal i j

end PortSmoothOneFormEigenbasis

end IndexTheory
