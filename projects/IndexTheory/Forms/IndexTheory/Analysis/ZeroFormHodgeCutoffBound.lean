import IndexTheory.Connection.HodgeLaplacianZeroFormConnectionBridge
import IndexTheory.Analysis.HodgeLaplacianCutoffBound
import DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.HeatFlow

/-! # Tensor realization and cutoff bounds for the zero-form Hodge Laplacian -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Elliptic DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [T2Space M] [I.Boundaryless] in
private theorem zero_formTensor_section_eq (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 0) :
    (smoothFormToTensor g α).toSection =
      (show Tensor0SField (I := I) (M := M) (n := ∞) 0 from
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

private theorem rawLap_formTensor_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 0) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    rawTensorConnLapSmooth g 0 0 (smoothFormToTensor g α) =
      -smoothFormToTensor g (metricHodgeLaplacianZeroForm g o α) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, zero_formTensor_section_eq,
    rawTensorConnLap_toRS0_eq_roughLap0SField]
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  have hr := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => TangentSpace I x) ℝ => T v)
    (rawBundleConnLap_multilinear_eq_roughLap0SField g
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x)
  have hc := congrArg
    (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => TangentSpace I x) ℝ => T v)
    (rawBundleConnLap_alternating_toContinuousMultilinearMap g (LeviCivita g) 0 α x)
  change rawBundleConnLap g ((LeviCivita g).alternating 0) (fun y => α y) x v =
    rawBundleConnLap g ((LeviCivita g).multilinear 0)
      (fun y => (α y).toContinuousMultilinearMap) x v at hc
  change rawBundleConnLap g ((LeviCivita g).multilinear 0)
      (fun y => (α y).toContinuousMultilinearMap) x v =
    roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
      (E := (TangentSpace I : M → Type _)) α) x v at hr
  have hz := congrArg (fun T : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℝ => T v)
    (metricHodgeLaplacianZeroForm_apply_eq_neg_rawBundleConnLap g o α x)
  change metricHodgeLaplacianZeroForm g o α x v =
    -(rawBundleConnLap g ((LeviCivita g).alternating 0) (fun y => α y) x v) at hz
  change tensor0SSpaceEvalScalar (I := I) x D *
      (roughLap0SField g (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) α) x v) =
    -(MixedSection.eval₀ (F := E) (E := TangentSpace I) x D *
      metricHodgeLaplacianZeroForm g o α x v)
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]
  have hD : D Fin.elim0 = D 0 := congrArg D (Subsingleton.elim _ _)
  rw [hD, ← hr, ← hc, hz]
  ring

/-- The canonical tensor inclusion realizes the zero-form Hodge Laplacian as
minus the raw connection Laplacian, with zero curvature potential. -/
theorem smoothFormToTensor_metricHodgeLaplacianZeroForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 0) :
    letI : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    smoothFormToTensor g (metricHodgeLaplacianZeroForm g o α) =
      -rawTensorConnLapSmooth g 0 0 (smoothFormToTensor g α) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  rw [rawLap_formTensor_zero, neg_neg]

variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The corresponding bound for the actual zero-form Hodge Laplacian uses the
same third-order tensor commutator with zero curvature potential. -/
theorem exists_zeroFormHodgeLaplacian_cutoff_commutator_jet_bound
    (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 0) (x : M),
      let R := metricHodgeLaplacianZeroForm g o (χ • α) -
        χ • metricHodgeLaplacianZeroForm g o α
      metricExteriorInnerAt g x (metricHodgeLaplacianZeroForm g o R x)
        (metricHodgeLaplacianZeroForm g o R x) ≤
      C * ∑ i ∈ Finset.range 4, riemannianFiberNormSq g 0 (0 + i) x
        ((iteratedCovGrad g 0 0 i (smoothFormToTensor g α)).toSection x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let K : HomTensorRSField (M := M) 0 0 0 I := 0
  let L := fun S : SmoothCcTensor g 0 0 =>
    homTensorRSFieldApply g 0 0 0 K S - rawTensorConnLapSmooth g 0 0 S
  have hL (α : DifferentialForm I M 0) :
      L (smoothFormToTensor g α) = smoothFormToTensor g (metricHodgeLaplacianZeroForm g o α) := by
    simpa only [L, K, homTensorRSFieldApply_zero_left, zero_sub] using
      (smoothFormToTensor_metricHodgeLaplacianZeroForm g o α).symm
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_scalar_commutator_jet_bound g 0 χ K
  refine ⟨C, hC, fun α x => ?_⟩
  have hh := hb (smoothFormToTensor g α) x
  change riemannianFiberNormSq g 0 0 x
    ((L (L (scalarSmul g 0 0 χ (smoothFormToTensor g α)) -
      scalarSmul g 0 0 χ (L (smoothFormToTensor g α)))).toSection x) ≤ _ at hh
  rw [← smoothFormToTensor_smul_smooth, hL, hL,
    ← smoothFormToTensor_smul_smooth, ← map_sub, hL,
    riemannianFiberNormSq_smoothFormToTensor] at hh
  simpa only [Nat.factorial_zero, Nat.cast_one, one_mul] using hh

/-- A smooth scalar cutoff followed by the actual Hodge Laplacian has a second-order jet bound. -/
theorem exists_zeroFormHodgeLaplacian_cutoff_scalarSmul_jet_bound (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 0) (x : M),
      metricExteriorInnerAt g x (metricHodgeLaplacianZeroForm g o (χ • α) x) (metricHodgeLaplacianZeroForm g o (χ • α) x) ≤
      C * ∑ i ∈ Finset.range 3, riemannianFiberNormSq g 0 (0 + i) x
        ((iteratedCovGrad g 0 0 i (smoothFormToTensor g α)).toSection x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let K : HomTensorRSField (M := M) 0 0 0 I := 0
  let L := fun S : SmoothCcTensor g 0 0 =>
    homTensorRSFieldApply g 0 0 0 K S - rawTensorConnLapSmooth g 0 0 S
  have hL (α : DifferentialForm I M 0) :
      L (smoothFormToTensor g α) = smoothFormToTensor g (metricHodgeLaplacianZeroForm g o α) := by
    simpa only [L, K, homTensorRSFieldApply_zero_left, zero_sub] using
      (smoothFormToTensor_metricHodgeLaplacianZeroForm g o α).symm
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_scalarSmul_jet_bound g 0 χ K
  refine ⟨C, hC, fun α x => ?_⟩
  have hh := hb (smoothFormToTensor g α) x
  change riemannianFiberNormSq g 0 0 x ((L (scalarSmul g 0 0 χ (smoothFormToTensor g α))).toSection x) ≤ _ at hh
  rw [← smoothFormToTensor_smul_smooth, hL,
    riemannianFiberNormSq_smoothFormToTensor] at hh
  simpa only [Nat.factorial_zero, Nat.cast_one, one_mul] using hh

/-- The actual scalar-cutoff Hodge commutator is bounded by derivatives through order one. -/
theorem exists_zeroFormHodgeLaplacian_cutoff_commutator_firstOrder_jet_bound (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 0) (x : M),
      metricExteriorInnerAt g x ((metricHodgeLaplacianZeroForm g o (χ • α) - χ • metricHodgeLaplacianZeroForm g o α) x) ((metricHodgeLaplacianZeroForm g o (χ • α) - χ • metricHodgeLaplacianZeroForm g o α) x) ≤
      C * ∑ i ∈ Finset.range 2, riemannianFiberNormSq g 0 (0 + i) x
        ((iteratedCovGrad g 0 0 i (smoothFormToTensor g α)).toSection x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let K : HomTensorRSField (M := M) 0 0 0 I := 0
  let L := fun S : SmoothCcTensor g 0 0 =>
    homTensorRSFieldApply g 0 0 0 K S - rawTensorConnLapSmooth g 0 0 S
  have hL (α : DifferentialForm I M 0) :
      L (smoothFormToTensor g α) = smoothFormToTensor g (metricHodgeLaplacianZeroForm g o α) := by
    simpa only [L, K, homTensorRSFieldApply_zero_left, zero_sub] using
      (smoothFormToTensor_metricHodgeLaplacianZeroForm g o α).symm
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_scalar_commutator_firstOrder_bound g 0 χ K
  refine ⟨C, hC, fun α x => ?_⟩
  have hh := hb (smoothFormToTensor g α) x
  change riemannianFiberNormSq g 0 0 x ((L (scalarSmul g 0 0 χ (smoothFormToTensor g α)) -
      scalarSmul g 0 0 χ (L (smoothFormToTensor g α))).toSection x) ≤ _ at hh
  rw [← smoothFormToTensor_smul_smooth, hL, hL,
    ← smoothFormToTensor_smul_smooth, ← map_sub,
    riemannianFiberNormSq_smoothFormToTensor] at hh
  simpa only [Nat.factorial_zero, Nat.cast_one, one_mul] using hh

end IndexTheory.Analysis

namespace IndexTheory.Analysis
section ScalarIdentification
open DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- The tensor inclusion of a smooth function as a zero-form agrees with the
canonical scalar tensor lift used by the scalar heat semigroup. -/
theorem smoothFormToTensor_ofFunction_eq_scalarCcLift
    (g : SmoothRiemannianMetric I M) (f : SmoothScalar g) :
    smoothFormToTensor g (DifferentialForm.ofFunction f.toFun f.smooth) = scalarCcLift g f := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  change MixedSection.eval₀ (F := E) (E := TangentSpace I) x D * f.toFun x =
    tensor0SSpaceEvalScalar (I := I) x D * f.toFun x
  erw [MixedSection.eval₀_apply, Tensor0SSpace.evalScalar_apply]

end ScalarIdentification
end IndexTheory.Analysis
