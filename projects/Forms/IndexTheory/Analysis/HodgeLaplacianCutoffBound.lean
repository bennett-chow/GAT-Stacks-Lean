import IndexTheory.Analysis.SmoothFormTensorLaplacian
import IndexTheory.Analysis.SmoothFormTensorNorm
import IndexTheory.Analysis.TensorScalarCutoffBounds
import IndexTheory.Analysis.TensorLaplacianCommutatorBound
import Mathlib.Tactic.Linter

/-! # Intrinsic finite-jet bounds for actual Hodge cutoff commutators -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

/-- The canonical tensor inclusion respects multiplication by a smooth scalar function. -/
theorem smoothFormToTensor_smul_smooth {k : ℕ} (g : SmoothRiemannianMetric I M)
    (χ : C^∞⟮I, M; ℝ⟯) (α : DifferentialForm I M k) :
    smoothFormToTensor g (χ • α) = scalarSmul g 0 k χ (smoothFormToTensor g α) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply ContinuousMultilinearMap.ext
  intro v
  change MixedSection.eval₀ (F := E) (E := TangentSpace I) x D * (χ x * α x v) =
    χ x * (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D * α x v)
  ring

variable [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The actual two-form Hodge Laplacian applied to its scalar-cutoff commutator
is bounded by the original form's covariant derivatives of orders zero through three. -/
theorem exists_twoFormHodgeLaplacian_cutoff_commutator_jet_bound
    (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 2) (x : M),
      let R := metricHodgeLaplacianTwoForm g o (χ • α) -
        χ • metricHodgeLaplacianTwoForm g o α
      metricExteriorInnerAt g x (metricHodgeLaplacianTwoForm g o R x)
        (metricHodgeLaplacianTwoForm g o R x) ≤
      C * ∑ i ∈ Finset.range 4, riemannianFiberNormSq g 0 (2 + i) x
        ((iteratedCovGrad g 0 2 i (smoothFormToTensor g α)).toSection x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let K := metricTensorTwoFormCurvaturePotential g
  let L := fun S : SmoothCcTensor g 0 2 =>
    homTensorRSFieldApply g 0 2 2 K S - rawTensorConnLapSmooth g 0 2 S
  have hL (α : DifferentialForm I M 2) :
      L (smoothFormToTensor g α) = smoothFormToTensor g (metricHodgeLaplacianTwoForm g o α) :=
    (smoothFormToTensor_metricHodgeLaplacianTwoForm g o α).symm
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_scalar_commutator_jet_bound g 2 χ K
  refine ⟨C, hC, fun α x => ?_⟩
  have hh := hb (smoothFormToTensor g α) x
  change riemannianFiberNormSq g 0 2 x
    ((L (L (scalarSmul g 0 2 χ (smoothFormToTensor g α)) -
      scalarSmul g 0 2 χ (L (smoothFormToTensor g α)))).toSection x) ≤ _ at hh
  rw [← smoothFormToTensor_smul_smooth, hL, hL,
    ← smoothFormToTensor_smul_smooth, ← map_sub, hL,
    riemannianFiberNormSq_smoothFormToTensor] at hh
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.mul_one] at hh
  have hpos := metricExteriorInnerAt_self_nonneg g x
    (metricHodgeLaplacianTwoForm g o
      (metricHodgeLaplacianTwoForm g o (χ • α) - χ • metricHodgeLaplacianTwoForm g o α) x)
  dsimp only
  linarith

/-- The corresponding bound for the actual one-form Hodge Laplacian uses the
same third-order tensor commutator and the canonical Ricci potential. -/
theorem exists_oneFormHodgeLaplacian_cutoff_commutator_jet_bound
    (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 1) (x : M),
      let R := metricHodgeLaplacianOneForm g o (χ • α) -
        χ • metricHodgeLaplacianOneForm g o α
      metricExteriorInnerAt g x (metricHodgeLaplacianOneForm g o R x)
        (metricHodgeLaplacianOneForm g o R x) ≤
      C * ∑ i ∈ Finset.range 4, riemannianFiberNormSq g 0 (1 + i) x
        ((iteratedCovGrad g 0 1 i (smoothFormToTensor g α)).toSection x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let K := metricTensorOneFormRicciPotential g
  let L := fun S : SmoothCcTensor g 0 1 =>
    homTensorRSFieldApply g 0 1 1 K S - rawTensorConnLapSmooth g 0 1 S
  have hL (α : DifferentialForm I M 1) :
      L (smoothFormToTensor g α) = smoothFormToTensor g (metricHodgeLaplacianOneForm g o α) :=
    (smoothFormToTensor_metricHodgeLaplacianOneForm g o α).symm
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_scalar_commutator_jet_bound g 1 χ K
  refine ⟨C, hC, fun α x => ?_⟩
  have hh := hb (smoothFormToTensor g α) x
  change riemannianFiberNormSq g 0 1 x
    ((L (L (scalarSmul g 0 1 χ (smoothFormToTensor g α)) -
      scalarSmul g 0 1 χ (L (smoothFormToTensor g α)))).toSection x) ≤ _ at hh
  rw [← smoothFormToTensor_smul_smooth, hL, hL,
    ← smoothFormToTensor_smul_smooth, ← map_sub, hL,
    riemannianFiberNormSq_smoothFormToTensor] at hh
  simpa only [Nat.factorial_one, Nat.cast_one, one_mul] using hh

/-- A smooth scalar cutoff followed by the actual Hodge Laplacian has a second-order jet bound. -/
theorem exists_oneFormHodgeLaplacian_cutoff_scalarSmul_jet_bound (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 1) (x : M),
      metricExteriorInnerAt g x (metricHodgeLaplacianOneForm g o (χ • α) x) (metricHodgeLaplacianOneForm g o (χ • α) x) ≤
      C * ∑ i ∈ Finset.range 3, riemannianFiberNormSq g 0 (1 + i) x
        ((iteratedCovGrad g 0 1 i (smoothFormToTensor g α)).toSection x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let K := metricTensorOneFormRicciPotential g
  let L := fun S : SmoothCcTensor g 0 1 =>
    homTensorRSFieldApply g 0 1 1 K S - rawTensorConnLapSmooth g 0 1 S
  have hL (α : DifferentialForm I M 1) :
      L (smoothFormToTensor g α) = smoothFormToTensor g (metricHodgeLaplacianOneForm g o α) :=
    (smoothFormToTensor_metricHodgeLaplacianOneForm g o α).symm
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_scalarSmul_jet_bound g 1 χ K
  refine ⟨C, hC, fun α x => ?_⟩
  have hh := hb (smoothFormToTensor g α) x
  change riemannianFiberNormSq g 0 1 x ((L (scalarSmul g 0 1 χ (smoothFormToTensor g α))).toSection x) ≤ _ at hh
  rw [← smoothFormToTensor_smul_smooth, hL,
    riemannianFiberNormSq_smoothFormToTensor] at hh
  simpa only [Nat.factorial_one, Nat.cast_one, one_mul] using hh

/-- The actual scalar-cutoff Hodge commutator is bounded by derivatives through order one. -/
theorem exists_oneFormHodgeLaplacian_cutoff_commutator_firstOrder_jet_bound (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 1) (x : M),
      metricExteriorInnerAt g x ((metricHodgeLaplacianOneForm g o (χ • α) - χ • metricHodgeLaplacianOneForm g o α) x) ((metricHodgeLaplacianOneForm g o (χ • α) - χ • metricHodgeLaplacianOneForm g o α) x) ≤
      C * ∑ i ∈ Finset.range 2, riemannianFiberNormSq g 0 (1 + i) x
        ((iteratedCovGrad g 0 1 i (smoothFormToTensor g α)).toSection x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let K := metricTensorOneFormRicciPotential g
  let L := fun S : SmoothCcTensor g 0 1 =>
    homTensorRSFieldApply g 0 1 1 K S - rawTensorConnLapSmooth g 0 1 S
  have hL (α : DifferentialForm I M 1) :
      L (smoothFormToTensor g α) = smoothFormToTensor g (metricHodgeLaplacianOneForm g o α) :=
    (smoothFormToTensor_metricHodgeLaplacianOneForm g o α).symm
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_scalar_commutator_firstOrder_bound g 1 χ K
  refine ⟨C, hC, fun α x => ?_⟩
  have hh := hb (smoothFormToTensor g α) x
  change riemannianFiberNormSq g 0 1 x ((L (scalarSmul g 0 1 χ (smoothFormToTensor g α)) -
      scalarSmul g 0 1 χ (L (smoothFormToTensor g α))).toSection x) ≤ _ at hh
  rw [← smoothFormToTensor_smul_smooth, hL, hL,
    ← smoothFormToTensor_smul_smooth, ← map_sub,
    riemannianFiberNormSq_smoothFormToTensor] at hh
  simpa only [Nat.factorial_one, Nat.cast_one, one_mul] using hh

/-- A smooth scalar cutoff followed by the actual Hodge Laplacian has a second-order jet bound. -/
theorem exists_twoFormHodgeLaplacian_cutoff_scalarSmul_jet_bound (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 2) (x : M),
      metricExteriorInnerAt g x (metricHodgeLaplacianTwoForm g o (χ • α) x) (metricHodgeLaplacianTwoForm g o (χ • α) x) ≤
      C * ∑ i ∈ Finset.range 3, riemannianFiberNormSq g 0 (2 + i) x
        ((iteratedCovGrad g 0 2 i (smoothFormToTensor g α)).toSection x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let K := metricTensorTwoFormCurvaturePotential g
  let L := fun S : SmoothCcTensor g 0 2 =>
    homTensorRSFieldApply g 0 2 2 K S - rawTensorConnLapSmooth g 0 2 S
  have hL (α : DifferentialForm I M 2) :
      L (smoothFormToTensor g α) = smoothFormToTensor g (metricHodgeLaplacianTwoForm g o α) :=
    (smoothFormToTensor_metricHodgeLaplacianTwoForm g o α).symm
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_scalarSmul_jet_bound g 2 χ K
  refine ⟨C, hC, fun α x => ?_⟩
  have hh := hb (smoothFormToTensor g α) x
  change riemannianFiberNormSq g 0 2 x ((L (scalarSmul g 0 2 χ (smoothFormToTensor g α))).toSection x) ≤ _ at hh
  rw [← smoothFormToTensor_smul_smooth, hL,
    riemannianFiberNormSq_smoothFormToTensor] at hh
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.mul_one] at hh
  have hpos := metricExteriorInnerAt_self_nonneg g x (metricHodgeLaplacianTwoForm g o (χ • α) x)
  linarith

/-- The actual scalar-cutoff Hodge commutator is bounded by derivatives through order one. -/
theorem exists_twoFormHodgeLaplacian_cutoff_commutator_firstOrder_jet_bound (χ : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : DifferentialForm I M 2) (x : M),
      metricExteriorInnerAt g x ((metricHodgeLaplacianTwoForm g o (χ • α) - χ • metricHodgeLaplacianTwoForm g o α) x) ((metricHodgeLaplacianTwoForm g o (χ • α) - χ • metricHodgeLaplacianTwoForm g o α) x) ≤
      C * ∑ i ∈ Finset.range 2, riemannianFiberNormSq g 0 (2 + i) x
        ((iteratedCovGrad g 0 2 i (smoothFormToTensor g α)).toSection x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let K := metricTensorTwoFormCurvaturePotential g
  let L := fun S : SmoothCcTensor g 0 2 =>
    homTensorRSFieldApply g 0 2 2 K S - rawTensorConnLapSmooth g 0 2 S
  have hL (α : DifferentialForm I M 2) :
      L (smoothFormToTensor g α) = smoothFormToTensor g (metricHodgeLaplacianTwoForm g o α) :=
    (smoothFormToTensor_metricHodgeLaplacianTwoForm g o α).symm
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_scalar_commutator_firstOrder_bound g 2 χ K
  refine ⟨C, hC, fun α x => ?_⟩
  have hh := hb (smoothFormToTensor g α) x
  change riemannianFiberNormSq g 0 2 x ((L (scalarSmul g 0 2 χ (smoothFormToTensor g α)) -
      scalarSmul g 0 2 χ (L (smoothFormToTensor g α))).toSection x) ≤ _ at hh
  rw [← smoothFormToTensor_smul_smooth, hL, hL,
    ← smoothFormToTensor_smul_smooth, ← map_sub,
    riemannianFiberNormSq_smoothFormToTensor] at hh
  norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one, Nat.mul_one] at hh
  have hpos := metricExteriorInnerAt_self_nonneg g x ((metricHodgeLaplacianTwoForm g o (χ • α) - χ • metricHodgeLaplacianTwoForm g o α) x)
  linarith

end IndexTheory.Analysis
