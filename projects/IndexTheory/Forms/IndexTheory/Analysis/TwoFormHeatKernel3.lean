import IndexTheory.Geometry.OddSignatureOperatorSpectrum3
import IndexTheory.Analysis.SpectralEta
import IndexTheory.Analysis.TwoFormHeatKernelSmoothness
import IndexTheory.Analysis.TwoFormHeatKernelSpectral

/-!
# The two-form heat semigroup and heat kernel on closed three-manifolds

The `L²` heat semigroup of the three-dimensional two-form Hodge Laplacian, its action on smooth
forms, the smooth heat kernel `K_t(x, y)` with its spectral expansion over the smooth eigenforms,
joint smoothness on `M × M`, and the uniform evaluation and moment bounds used to sum heat
weights.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

section PortPrelude
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The two-form Hodge Laplacian of a closed oriented Riemannian three-manifold is symmetric for
the `L²` pairing. -/
theorem metricHodgeLaplacian3Two_symmetric (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 2) :
    metricFormL2Inner g (metricHodgeLaplacian3Two g o α) β =
      metricFormL2Inner g α (metricHodgeLaplacian3Two g o β) := by
  rw [metricFormL2Inner_symm g α, metricHodgeLaplacian3Two_pairing,
    metricHodgeLaplacian3Two_pairing]
  rw [metricFormL2Inner_symm g (metricCodifferential3Two g o β),
    metricFormL2Inner_symm g (DifferentialForm.exteriorDerivative β)]

end PortPrelude

section PortHodgeLaplacianEigenvalue
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- Every eigenvalue of the actual smooth two-form Hodge Laplacian on a closed
oriented three-manifold is nonnegative, by its geometric energy identity. -/
theorem metricHodgeLaplacianTwoForm_eigenvalue_nonneg3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (metricHodgeLaplacian3Two g o) μ) : 0 ≤ μ := by
  obtain ⟨α, hα⟩ := hμ.exists_hasEigenvector
  have hpos : 0 < metricFormL2Inner g α α := by
    apply lt_of_le_of_ne (metricFormL2Inner_self_nonneg g α)
    intro h
    exact hα.2 ((metricFormL2Inner_self_eq_zero g α).mp h.symm)
  have h := metricHodgeLaplacian3Two_pairing g o α α
  rw [hα.apply_eq_smul, metricFormL2Inner_smul_left] at h
  have hd := metricFormL2Inner_self_nonneg g (DifferentialForm.exteriorDerivative α)
  have hδ := metricFormL2Inner_self_nonneg g (metricCodifferential3Two g o α)
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ μ * metricFormL2Inner g α α) hpos

/-- Negative real numbers have zero smooth Hodge eigenspace. -/
theorem metricHodgeLaplacianTwoForm_eigenspace_eq_bot_of_neg3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {μ : ℝ} (hμ : μ < 0) : eigenspace (metricHodgeLaplacian3Two g o) μ = ⊥ := by
  by_contra h
  exact (not_le_of_gt hμ) (metricHodgeLaplacianTwoForm_eigenvalue_nonneg3 g o h)

/-- Distinct eigenspaces of the actual Hodge Laplacian are orthogonal for the
canonical integrated exterior metric. -/
theorem metricHodgeLaplacianTwoForm_eigenspaces_orthogonal3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {μ ν : ℝ} (hne : μ ≠ ν) (α β : DifferentialForm I M 2)
    (hα : α ∈ eigenspace (metricHodgeLaplacian3Two g o) μ)
    (hβ : β ∈ eigenspace (metricHodgeLaplacian3Two g o) ν) :
    metricFormL2Inner g α β = 0 := by
  have h := metricHodgeLaplacian3Two_symmetric g o α β
  rw [mem_eigenspace_iff.mp hα, mem_eigenspace_iff.mp hβ,
    metricFormL2Inner_smul_left, metricFormL2Inner_smul_right] at h
  have he : (μ - ν) * metricFormL2Inner g α β = 0 := by linarith
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)

end PortHodgeLaplacianEigenvalue


section PortHodgeLaplacianTwoFormEigenspaces
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff
open IndexTheory.Analysis


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- Every eigenspace of the actual smooth Hodge Laplacian on two-forms of a
closed oriented three-manifold has finite dimension. -/
theorem metricHodgeLaplacianTwoForm_eigenspace_finiteDimensional3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (ν : ℝ) :
    FiniteDimensional ℝ (eigenspace (metricHodgeLaplacian3Two g o) ν) := by
  let c : ℝ := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  by_cases hc : ν + c = 0
  · have hz : eigenspace (metricHodgeLaplacian3Two g o) ν = ⊥ := by
      apply le_antisymm ?_ bot_le
      intro α hα
      change α = 0
      apply smoothFormToAlternatingL2_injective g 2
      have h := twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two g o α
      rw [mem_eigenspace_iff.mp hα, ← add_smul] at h
      change twoFormCurvatureShiftedResolvent g
        (smoothFormToAlternatingL2 g 2 ((ν + c) • α)) = _ at h
      rw [hc, zero_smul, map_zero, map_zero] at h
      exact h.symm.trans (map_zero _).symm
    rw [hz]
    infer_instance
  · have heig (α : eigenspace (metricHodgeLaplacian3Two g o) ν) :
        smoothFormToAlternatingL2 g 2 α ∈
          eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap (ν + c)⁻¹ := by
      apply mem_eigenspace_iff.mpr
      have h := twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two g o α
      rw [mem_eigenspace_iff.mp α.property, ← add_smul, map_smul, map_smul] at h
      calc
        twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) =
            (ν + c)⁻¹ • ((ν + c) • twoFormCurvatureShiftedResolvent g
              (smoothFormToAlternatingL2 g 2 α)) := (inv_smul_smul₀ hc _).symm
        _ = (ν + c)⁻¹ • smoothFormToAlternatingL2 g 2 α :=
          congrArg (fun u => (ν + c)⁻¹ • u) h
    let J : eigenspace (metricHodgeLaplacian3Two g o) ν →ₗ[ℝ]
        eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap (ν + c)⁻¹ :=
      ((smoothFormToAlternatingL2 g 2).comp
        (eigenspace (metricHodgeLaplacian3Two g o) ν).subtype).codRestrict _ heig
    let : FiniteDimensional ℝ
        (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap (ν + c)⁻¹) :=
      twoFormCurvatureShiftedResolvent_eigenspace_finiteDimensional g _
    apply FiniteDimensional.of_injective J
    intro α β h
    apply Subtype.ext
    exact smoothFormToAlternatingL2_injective g 2 (congrArg Subtype.val h)

/-- The space of actual smooth harmonic two-forms on a closed oriented
three-manifold has finite dimension. -/
theorem metricHodgeLaplacianTwoForm_ker_finiteDimensional3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    FiniteDimensional ℝ (metricHodgeLaplacian3Two g o).ker := by
  rw [← Module.End.eigenspace_zero (metricHodgeLaplacian3Two g o)]
  exact metricHodgeLaplacianTwoForm_eigenspace_finiteDimensional3 g o 0

end PortHodgeLaplacianTwoFormEigenspaces


section PortTwoFormResolventEigenspaceEquiv
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

private theorem smooth_eigenform_resolvent_TwoFormResolventEigenspaceEquiv
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {μ : ℝ} (hμ : μ ≠ 0)
    (α : eigenspace (metricHodgeLaplacian3Two g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))) :
    smoothFormToAlternatingL2 g 2 α ∈
      eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ := by
  apply mem_eigenspace_iff.mpr
  have h := twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two g o α
  rw [mem_eigenspace_iff.mp α.property, ← add_smul, sub_add_cancel,
    map_smul, map_smul] at h
  calc
    twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) =
        μ • (μ⁻¹ • twoFormCurvatureShiftedResolvent g
          (smoothFormToAlternatingL2 g 2 α)) := by
      rw [smul_smul, mul_inv_cancel₀ hμ, one_smul]
    _ = μ • smoothFormToAlternatingL2 g 2 α := congrArg (fun u => μ • u) h

/-- The canonical L² inclusion identifies the smooth differential eigenspace
with the corresponding eigenspace of the actual completed curvature resolvent. -/
def hodgeTwoFormResolventEigenspaceEquiv3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {μ : ℝ} (hμ : μ ≠ 0) :
    eigenspace (metricHodgeLaplacian3Two g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) ≃ₗ[ℝ]
      eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ := by
  let J := ((smoothFormToAlternatingL2 g 2).comp
    (eigenspace (metricHodgeLaplacian3Two g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))).subtype).codRestrict _
        (smooth_eigenform_resolvent_TwoFormResolventEigenspaceEquiv g o hμ)
  refine LinearEquiv.ofBijective J ⟨?_, ?_⟩
  · intro α β h
    apply Subtype.ext
    exact smoothFormToAlternatingL2_injective g 2 (congrArg Subtype.val h)
  · intro f
    obtain ⟨α, hα, he⟩ := exists_smooth_hodge3_eigenform_of_resolvent_eigenvector g o
      f μ (mem_eigenspace_iff.mp f.property)
    refine ⟨⟨α, mem_eigenspace_iff.mpr he⟩, ?_⟩
    exact Subtype.ext hα

/-- The forward eigenspace equivalence is the original smooth-to-L² map. -/
@[simp] theorem hodgeTwoFormResolventEigenspaceEquiv_apply_coe3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {μ : ℝ} (hμ : μ ≠ 0)
    (α : eigenspace (metricHodgeLaplacian3Two g o)
      (μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))) :
    (hodgeTwoFormResolventEigenspaceEquiv3 g o hμ α :
      (tensorL2AlternatingProjection g 2).range) = smoothFormToAlternatingL2 g 2 α := rfl

/-- The inverse returns a smooth eigenform representing the original completed
vector, rather than an unrelated smooth eigenvector. -/
@[simp] theorem hodgeTwoFormResolventEigenspaceEquiv_symm_toL23
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {μ : ℝ} (hμ : μ ≠ 0)
    (f : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
    smoothFormToAlternatingL2 g 2
      ((hodgeTwoFormResolventEigenspaceEquiv3 g o hμ).symm f) = f := by
  exact congrArg Subtype.val
    ((hodgeTwoFormResolventEigenspaceEquiv3 g o hμ).apply_symm_apply f)

end Analysis

end PortTwoFormResolventEigenspaceEquiv


section PortTwoFormHeatSemigroup
open Bundle Manifold Module.End
open scoped Manifold ContDiff
open DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

/-- The contraction semigroup determined by the actual two-form resolvent. -/
def twoFormHeatSemigroup3 : BoundedC0Semigroup (tensorL2AlternatingProjection g 2).range :=
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  let rate := fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
    (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  let hrate : ∀ i, 0 ≤ rate i := fun i =>
    twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3 g o i.1.property
  { toFun := abstractSpectralSemigroup b hrate
    apply_zero := abstractSpectralSemigroup_apply_zero b hrate
    apply_add := fun _ _ ht hs => abstractSpectralSemigroup_apply_add b hrate ht hs
    opNorm_le_one := fun t _ => abstractSpectralSemigroup_opNorm_le_one b hrate t
    continuousOn_apply := abstractSpectralSemigroup_continuousOn b hrate }

/-- Every actual spectral coefficient evolves by its nonnegative heat rate. -/
theorem twoFormHeatSemigroup_repr_apply3 {t : ℝ} (ht : 0 ≤ t)
    (f : (tensorL2AlternatingProjection g 2).range)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (twoFormCurvatureShiftedResolventEigenbasis g).repr (twoFormHeatSemigroup3 g o t f) i =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        (twoFormCurvatureShiftedResolventEigenbasis g).repr f i := by
  exact abstractSpectralSemigroup_repr_apply (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3
      g o j.1.property) ht f i

/-- The semigroup acts exponentially on the actual resolvent eigenbasis. -/
theorem twoFormHeatSemigroup_apply_basis3 {t : ℝ} (ht : 0 ≤ t)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    twoFormHeatSemigroup3 g o t (twoFormCurvatureShiftedResolventEigenbasis g i) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) •
        twoFormCurvatureShiftedResolventEigenbasis g i := by
  exact abstractSpectralSemigroup_apply_basis (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3
      g o j.1.property) ht i

end Analysis

end PortTwoFormHeatSemigroup


section PortTwoFormHeatSemigroupPositivity
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- At nonnegative time the actual spectral two-form heat operator is self-adjoint. -/
theorem twoFormHeatSemigroup_isSelfAdjoint3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {t : ℝ} (ht : 0 ≤ t) : IsSelfAdjoint (twoFormHeatSemigroup3 g o t) := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).isSelfAdjoint_of_repr_apply
    (twoFormHeatSemigroup3 g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun f i => twoFormHeatSemigroup_repr_apply3 g o ht f i)

/-- The actual two-form heat operator has a nonnegative quadratic form. -/
theorem twoFormHeatSemigroup_inner_nonneg3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {t : ℝ} (ht : 0 ≤ t) (f : (tensorL2AlternatingProjection g 2).range) :
    0 ≤ ⟪f, twoFormHeatSemigroup3 g o t f⟫ := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).inner_nonneg_of_repr_apply
    (twoFormHeatSemigroup3 g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun u i => twoFormHeatSemigroup_repr_apply3 g o ht u i)
    (fun _ => (Real.exp_pos _).le) f

/-- No nonzero alternating L² form is annihilated in finite nonnegative heat time. -/
theorem twoFormHeatSemigroup_injective3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {t : ℝ} (ht : 0 ≤ t) : Function.Injective (twoFormHeatSemigroup3 g o t) := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).injective_of_repr_apply
    (twoFormHeatSemigroup3 g o t)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun f i => twoFormHeatSemigroup_repr_apply3 g o ht f i)
    (fun _ => ne_of_gt (Real.exp_pos _))

end Analysis

end PortTwoFormHeatSemigroupPositivity


section PortTwoFormHeatSemigroupEigenforms
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

/-- Heat flow commutes with the actual shifted curvature resolvent. -/
theorem twoFormHeatSemigroup_commute_resolvent3 {t : ℝ} (ht : 0 ≤ t) :
    Commute (twoFormHeatSemigroup3 g o t) (twoFormCurvatureShiftedResolvent g) := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).commute_of_repr_apply
    (twoFormHeatSemigroup3 g o t) (twoFormCurvatureShiftedResolvent g)
    (fun i => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun i => (i.1 : ℝ)) (fun f i => twoFormHeatSemigroup_repr_apply3 g o ht f i)
    (twoFormCurvatureShiftedResolvent_repr_apply g)

/-- Heat flow acts exponentially on every actual resolvent eigenvector, not just chosen basis vectors. -/
theorem twoFormHeatSemigroup_apply_of_resolvent_eigenvector3
    {t : ℝ} (ht : 0 ≤ t) {μ : ℝ} (f : (tensorL2AlternatingProjection g 2).range)
    (hf : twoFormCurvatureShiftedResolvent g f = μ • f) :
    twoFormHeatSemigroup3 g o t f =
      Real.exp (-(μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) • f := by
  exact (twoFormCurvatureShiftedResolventEigenbasis g).apply_eigenvector_of_repr_apply
    (twoFormCurvatureShiftedResolvent g) (twoFormHeatSemigroup3 g o t)
    (fun i => (i.1 : ℝ))
    (fun z => Real.exp (-(z⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (twoFormCurvatureShiftedResolvent_repr_apply g)
    (fun x i => twoFormHeatSemigroup_repr_apply3 g o ht x i) f hf

/-- A smooth Hodge eigenform evolves by its actual differential eigenvalue. -/
theorem twoFormHeatSemigroup_apply_smooth_eigenform3
    {t : ℝ} (ht : 0 ≤ t) {ν : ℝ} (α : DifferentialForm I M 2)
    (hα : metricHodgeLaplacian3Two g o α = ν • α) :
    twoFormHeatSemigroup3 g o t (smoothFormToAlternatingL2 g 2 α) =
      Real.exp (-ν * t) • smoothFormToAlternatingL2 g 2 α := by
  by_cases hz : α = 0
  · subst α
    simp only [map_zero, smul_zero]
  have hν : 0 ≤ ν := metricHodgeLaplacianTwoForm_eigenvalue_nonneg3 g o
    (Module.End.hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hα, hz⟩)
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  have hc : ν + c ≠ 0 := by dsimp [c]; positivity
  have he : twoFormCurvatureShiftedResolvent g (smoothFormToAlternatingL2 g 2 α) =
      (ν + c)⁻¹ • smoothFormToAlternatingL2 g 2 α := by
    have h := twoFormCurvatureShiftedResolvent_metricHodgeLaplacian3Two g o α
    rw [hα, ← add_smul, map_smul, map_smul] at h
    calc
      _ = (ν + c)⁻¹ • ((ν + c) • twoFormCurvatureShiftedResolvent g
          (smoothFormToAlternatingL2 g 2 α)) := (inv_smul_smul₀ hc _).symm
      _ = _ := congrArg (fun u => (ν + c)⁻¹ • u) h
  rw [twoFormHeatSemigroup_apply_of_resolvent_eigenvector3 g o ht _ he]
  simp only [inv_inv, c, add_sub_cancel_right]

/-- Every smooth harmonic two-form is fixed by the actual heat semigroup. -/
theorem twoFormHeatSemigroup_apply_harmonic3
    {t : ℝ} (ht : 0 ≤ t) (α : (metricHodgeLaplacian3Two g o).ker) :
    twoFormHeatSemigroup3 g o t (smoothFormToAlternatingL2 g 2 α) =
      smoothFormToAlternatingL2 g 2 α := by
  have hα : metricHodgeLaplacian3Two g o α = (0 : ℝ) • (α : DifferentialForm I M 2) := by
    simpa only [zero_smul] using LinearMap.mem_ker.mp α.property
  rw [twoFormHeatSemigroup_apply_smooth_eigenform3 g o ht _ hα]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_smul]

end Analysis

end PortTwoFormHeatSemigroupEigenforms


section PortTwoFormHeatEquation
open Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff RealInnerProductSpace

namespace Analysis

private theorem resolvent_diagonal_derivative_TwoFormHeatEquation
    {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (b : HilbertBasis ι ℝ V) (R S D : V →L[ℝ] V) (r : ι → ℝ) (c : ℝ)
    (hR : ∀ x i, b.repr (R x) i = r i * b.repr x i)
    (hD : ∀ x i, b.repr (D x) i = -((r i)⁻¹ - c) * b.repr (S x) i)
    (hr : ∀ i, r i ≠ 0) (f : V) : R (c • S f - D f) = S f := by
  apply b.repr.injective
  ext i
  rw [hR, map_sub, map_smul]
  simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [hD]
  field_simp [hr i]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

/-- The bounded positive-time derivative of the actual two-form heat semigroup. -/
def twoFormHeatSemigroupDeriv3 (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  abstractSpectralSemigroupDerivCLM (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3
      g o i.1.property) t ht

private theorem heatDerivative_repr_apply_TwoFormHeatEquation {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (twoFormCurvatureShiftedResolventEigenbasis g).repr
        (twoFormHeatSemigroupDeriv3 g o t ht f) i =
      (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) *
        Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)) *
        (twoFormCurvatureShiftedResolventEigenbasis g).repr f i :=
  abstractSpectralSemigroupDeriv_repr_apply (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3
      g o j.1.property) ht f i

private theorem heat_resolvent_derivative_TwoFormHeatEquation {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormCurvatureShiftedResolvent g
        ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormHeatSemigroup3 g o t f -
          twoFormHeatSemigroupDeriv3 g o t ht f) = twoFormHeatSemigroup3 g o t f := by
  refine resolvent_diagonal_derivative_TwoFormHeatEquation
    (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormCurvatureShiftedResolvent g) (twoFormHeatSemigroup3 g o t)
    (twoFormHeatSemigroupDeriv3 g o t ht) (fun i => (i.1 : ℝ))
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
    (twoFormCurvatureShiftedResolvent_repr_apply g) ?_
    (fun i => ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property)) f
  intro x i
  exact (heatDerivative_repr_apply_TwoFormHeatEquation g o ht x i).trans
    ((mul_assoc _ _ _).trans
      (congrArg (fun z => -((i.1 : ℝ)⁻¹ -
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * z)
        (twoFormHeatSemigroup_repr_apply3 g o ht.le x i).symm))

/-- At every positive time heat flow lies in the actual self-adjoint Hodge domain. -/
theorem twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain3
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatSemigroup3 g o t f ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [hodgeLaplacianTwoFormL2_domain]
  exact ⟨(‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormHeatSemigroup3 g o t f -
    twoFormHeatSemigroupDeriv3 g o t ht f, heat_resolvent_derivative_TwoFormHeatEquation g o ht f⟩

/-- The self-adjoint Hodge action equals minus the bounded heat derivative. -/
theorem hodgeLaplacianTwoFormL2_heatSemigroup3
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 2).range) :
    hodgeLaplacianTwoFormL2 g
        ⟨twoFormHeatSemigroup3 g o t f,
          twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain3 g o ht f⟩ =
      -twoFormHeatSemigroupDeriv3 g o t ht f := by
  let v := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormHeatSemigroup3 g o t f -
    twoFormHeatSemigroupDeriv3 g o t ht f
  have he : twoFormCurvatureShiftedResolvent g v = twoFormHeatSemigroup3 g o t f :=
    heat_resolvent_derivative_TwoFormHeatEquation g o ht f
  have ha :
      (⟨twoFormCurvatureShiftedResolvent g v,
        by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨v, rfl⟩⟩ :
          (hodgeLaplacianTwoFormL2 g).domain) =
      ⟨twoFormHeatSemigroup3 g o t f,
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain3 g o ht f⟩ := Subtype.ext he
  have h := hodgeLaplacianTwoFormL2_apply_resolvent g v
  rw [ha, he] at h
  rw [h]
  dsimp only [v]
  abel

/-- Heat flow solves the actual Hodge heat equation in L² at every positive time. -/
theorem twoFormHeatSemigroup_hasDerivAt3
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 2).range) :
    HasDerivAt (fun s => twoFormHeatSemigroup3 g o s f)
      (-hodgeLaplacianTwoFormL2 g
        ⟨twoFormHeatSemigroup3 g o t f,
          twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain3 g o ht f⟩) t := by
  rw [hodgeLaplacianTwoFormL2_heatSemigroup3 g o ht f, neg_neg]
  exact abstractSpectralSemigroup_hasDerivAt (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3
      g o i.1.property) ht f

/-- The positive-time derivative has the universal spectral operator-norm bound. -/
theorem twoFormHeatSemigroupDeriv_opNorm_le3 (t : ℝ) (ht : 0 < t) :
    ‖twoFormHeatSemigroupDeriv3 g o t ht‖ ≤ 1 / (Real.exp 1 * t) :=
  abstractSpectralSemigroupDerivCLM_opNorm_le (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3
      g o i.1.property) t ht

end Analysis

end PortTwoFormHeatEquation


section PortTwoFormHeatSmoothing
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private theorem heat_resolvent_factorization_TwoFormHeatSmoothing {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatSemigroup3 g o t f = twoFormCurvatureShiftedResolvent g
      (twoFormHeatSemigroup3 g o (t / 2)
        ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
          twoFormHeatSemigroup3 g o (t / 2) f -
          twoFormHeatSemigroupDeriv3 g o (t / 2) (half_pos ht) f)) := by
  let B := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
    twoFormHeatSemigroup3 g o (t / 2) f -
    twoFormHeatSemigroupDeriv3 g o (t / 2) (half_pos ht) f
  have h := twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g
    ⟨twoFormHeatSemigroup3 g o (t / 2) f,
      twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain3 g o (half_pos ht) f⟩
  rw [hodgeLaplacianTwoFormL2_heatSemigroup3 g o (half_pos ht) f] at h
  have hb : twoFormCurvatureShiftedResolvent g B = twoFormHeatSemigroup3 g o (t / 2) f := by
    simpa only [B, sub_eq_add_neg, add_comm] using h
  calc
    _ = twoFormHeatSemigroup3 g o (t / 2) (twoFormHeatSemigroup3 g o (t / 2) f) := by
      have ha := congrArg (fun L => L f) ((twoFormHeatSemigroup3 g o).apply_add
        (t / 2) (t / 2) (half_pos ht).le (half_pos ht).le)
      simpa only [add_halves, ContinuousLinearMap.comp_apply] using ha
    _ = twoFormHeatSemigroup3 g o (t / 2) (twoFormCurvatureShiftedResolvent g B) :=
      congrArg (twoFormHeatSemigroup3 g o (t / 2)) hb.symm
    _ = _ := congrArg (fun L => L B)
      (twoFormHeatSemigroup_commute_resolvent3 g o (half_pos ht).le).eq

variable [NeZero (Module.finrank ℝ E)]

private theorem heat_realization_of_coeff_TwoFormHeatSmoothing {σ : ℝ} (hσ : 0 ≤ σ)
    (v : TensorHs g 0 2 σ) (u : TensorL2 0 2 g)
    (h : ∀ i, v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2) u i) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hσ v = u := by
  apply (tensorResolventHilbertEigenbasisSigma (tensorResolventL2_isCompactOperator g 0 2)).repr.injective
  ext i
  change tensorL2Coeff _ (tensorHsToL2 _ hσ v) i = _
  rw [tensorHsToL2_tensorL2Coeff]
  exact h i

private theorem heat_even_sobolev_TwoFormHeatSmoothing (k : ℕ) :
    ∀ {t : ℝ}, 0 < t → ∀ f : (tensorL2AlternatingProjection g 2).range,
      ∃ v : TensorHs g 0 2 ((2 * k : ℕ) : ℝ), ∀ i,
        v.coeff i = tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 2)
          (twoFormHeatSemigroup3 g o t f : TensorL2 0 2 g) i := by
  let hc := tensorResolventL2_isCompactOperator g 0 2
  induction k with
  | zero =>
    intro t ht f
    have hzero : ((2 * 0 : ℕ) : ℝ) = 0 := by norm_num
    rw [hzero]
    refine ⟨(tensorHsZeroEquivL2 hc).symm (twoFormHeatSemigroup3 g o t f), ?_⟩
    exact tensorHsZeroEquivL2_symm_coeff hc _
  | succ k ih =>
    intro t ht f
    let B := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
      twoFormHeatSemigroup3 g o (t / 2) f -
      twoFormHeatSemigroupDeriv3 g o (t / 2) (half_pos ht) f
    let F := twoFormHeatSemigroup3 g o (t / 2) B
    let u : TensorL2 0 2 g := twoFormHeatSemigroup3 g o t f
    have huR : twoFormHeatSemigroup3 g o t f = twoFormCurvatureShiftedResolvent g F :=
      heat_resolvent_factorization_TwoFormHeatSmoothing g o ht f
    obtain ⟨v, hv⟩ := ih ht f
    obtain ⟨w, hw⟩ := ih (half_pos ht) B
    have hvL : tensorHsToL2 hc (by positivity) v = u :=
      heat_realization_of_coeff_TwoFormHeatSmoothing g (by positivity) v u hv
    have hwL : tensorHsToL2 hc (by positivity) w = (F : TensorL2 0 2 g) :=
      heat_realization_of_coeff_TwoFormHeatSmoothing g (by positivity) w F hw
    let z : TensorHs g 0 2 ((2 * k : ℕ) : ℝ) :=
      w - tensorHsTwoFormCurvaturePotential g (2 * k) v -
        ‖alternatingL2TwoFormCurvaturePotential g‖ • v
    have hVL := congrArg (fun L => L v) (tensorHsTwoFormCurvaturePotential_toL2 g (2 * k))
    simp only [ContinuousLinearMap.comp_apply] at hVL
    have hzL : tensorHsToL2 hc (by positivity) z =
        (F : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g u -
          ‖alternatingL2TwoFormCurvaturePotential g‖ • u := by
      simp only [z, map_sub, map_smul]
      rw [hVL, hvL, hwL]
    have hR : u = tensorResolventL2 g 0 2
        ((F : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g u -
          ‖alternatingL2TwoFormCurvaturePotential g‖ • u) := by
      have h := congrArg (TensorH1ComplToTensorL2 g 0 2)
        (twoFormCurvatureShiftedSolution_eq_tensorResolvent g F)
      change (twoFormCurvatureShiftedResolvent g F : TensorL2 0 2 g) =
        tensorResolventL2 g 0 2 ((F : TensorL2 0 2 g) -
          tensorL2TwoFormCurvaturePotential g (twoFormCurvatureShiftedResolvent g F) -
          ‖alternatingL2TwoFormCurvaturePotential g‖ •
            (twoFormCurvatureShiftedResolvent g F : TensorL2 0 2 g)) at h
      rw [← huR] at h
      exact h
    have horder : ((2 * (k + 1) : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) + 2 := by
      push_cast
      ring
    rw [horder]
    refine ⟨tensorHsEquivOfFractionalPower _ _ z, ?_⟩
    have hLift := tensorHsEquivOfFractionalPower_addTwo_toL2_apply g 0 2
      (by positivity : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ)) z
    rw [hzL, ← hR] at hLift
    intro i
    have hcoeff := congrArg (fun T => tensorL2Coeff hc T i) hLift
    rw [tensorHsToL2_tensorL2Coeff] at hcoeff
    exact hcoeff

private theorem heat_smooth_tensor_TwoFormHeatSmoothing {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ∃ T : SmoothCcTensor g 0 2,
      (T : TensorL2 0 2 g) = (twoFormHeatSemigroup3 g o t f : TensorL2 0 2 g) := by
  apply spectralSmoothRealizesAsSmooth_holds g
  intro σ hσ
  obtain ⟨k, hk⟩ := exists_nat_gt σ
  obtain ⟨v, hv⟩ := heat_even_sobolev_TwoFormHeatSmoothing g o k ht f
  have hσk : σ ≤ ((2 * k : ℕ) : ℝ) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨tensorHsInclusion hσk v, heat_realization_of_coeff_TwoFormHeatSmoothing g hσ _ _ ?_⟩
  intro i
  exact hv i

omit [NeZero (Module.finrank ℝ E)] in
/-- At every positive time, heat flow of an arbitrary alternating L² input has
an actual smooth two-form representative with exactly the same L² value. -/
theorem exists_smooth_twoFormHeatSemigroup3 {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ∃ α : DifferentialForm I M 2, smoothFormToAlternatingL2 g 2 α =
      twoFormHeatSemigroup3 g o t f := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨T, hT⟩ := heat_smooth_tensor_TwoFormHeatSmoothing g o ht f
  refine ⟨smoothTensorAlternatingForm g T, Subtype.ext ?_⟩
  rw [smoothFormToAlternatingL2_coe, smoothFormToTensor_smoothTensorAlternatingForm,
    ← tensorL2AlternatingProjection_coe, hT]
  obtain ⟨v, hv⟩ := (twoFormHeatSemigroup3 g o t f).property
  rw [← hv]
  exact tensorL2AlternatingProjection_idem g 2 v

omit [NeZero (Module.finrank ℝ E)] in
/-- The positive-time heat operator with values in actual smooth two-forms. -/
def smoothTwoFormHeatSemigroup3 (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ] DifferentialForm I M 2 :=
  (LinearEquiv.ofInjective (smoothFormToAlternatingL2 g 2)
    (smoothFormToAlternatingL2_injective g 2)).symm.toLinearMap.comp
      ((twoFormHeatSemigroup3 g o t).toLinearMap.codRestrict
        (smoothFormToAlternatingL2 g 2).range (exists_smooth_twoFormHeatSemigroup3 g o ht))

omit [NeZero (Module.finrank ℝ E)] in
/-- The smooth heat operator realizes exactly the original completed heat flow. -/
theorem smoothTwoFormHeatSemigroup_toL23 (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothFormToAlternatingL2 g 2 (smoothTwoFormHeatSemigroup3 g o t ht f) =
      twoFormHeatSemigroup3 g o t f := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective (smoothFormToAlternatingL2 g 2)
      (smoothFormToAlternatingL2_injective g 2)).apply_symm_apply
        ⟨twoFormHeatSemigroup3 g o t f, exists_smooth_twoFormHeatSemigroup3 g o ht f⟩)

omit [NeZero (Module.finrank ℝ E)] in
/-- The smooth realization is compatible with the original heat semigroup law. -/
theorem smoothTwoFormHeatSemigroup_apply_add3 (t s : ℝ) (ht : 0 < t) (hs : 0 ≤ s)
    (f : (tensorL2AlternatingProjection g 2).range) :
    smoothTwoFormHeatSemigroup3 g o (t + s) (by linarith) f =
      smoothTwoFormHeatSemigroup3 g o t ht (twoFormHeatSemigroup3 g o s f) := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL23, smoothTwoFormHeatSemigroup_toL23]
  exact congrArg (fun L => L f) ((twoFormHeatSemigroup3 g o).apply_add t s ht.le hs)

end Analysis

end PortTwoFormHeatSmoothing


section PortSmoothTwoFormEigenbasis
open Manifold DifferentialGeometry Module.End
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [I.Boundaryless] [T2Space M]

/-- The unique smooth two-form representing a vector of the actual completed
resolvent Hilbert basis. It retains the original tensor L² normalization. -/
def hodgeTwoFormEigenform3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    DifferentialForm I M 2 :=
  ((hodgeTwoFormResolventEigenspaceEquiv3 g o
    (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))).symm
      ⟨twoFormCurvatureShiftedResolventEigenbasis g i,
        mem_eigenspace_iff.mpr (twoFormCurvatureShiftedResolventEigenbasis_apply g i)⟩ :
          DifferentialForm I M 2)

/-- Smooth realization preserves the original completed basis vector. -/
@[simp] theorem hodgeTwoFormEigenform_toL23
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    smoothFormToAlternatingL2 g 2 (hodgeTwoFormEigenform3 g o i) =
      twoFormCurvatureShiftedResolventEigenbasis g i :=
  hodgeTwoFormResolventEigenspaceEquiv_symm_toL23 g o _ _

/-- These representatives solve the actual differential Hodge eigen-equation. -/
theorem metricHodgeLaplacianTwoForm_eigenform3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    metricHodgeLaplacian3Two g o (hodgeTwoFormEigenform3 g o i) =
      ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) •
        hodgeTwoFormEigenform3 g o i :=
  mem_eigenspace_iff.mp
    ((hodgeTwoFormResolventEigenspaceEquiv3 g o
      (ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property))).symm
        ⟨twoFormCurvatureShiftedResolventEigenbasis g i,
          mem_eigenspace_iff.mpr (twoFormCurvatureShiftedResolventEigenbasis_apply g i)⟩).property

/-- The tensor/exterior normalization factor in degree two is explicit:
twice the exterior L² pairing is the Kronecker pairing of the original basis. -/
theorem metricFormL2Inner_hodgeTwoFormEigenform3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i j : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    2 * metricFormL2Inner g (hodgeTwoFormEigenform3 g o i) (hodgeTwoFormEigenform3 g o j) =
      if i = j then 1 else 0 := by
  classical
  have h := smoothFormToAlternatingL2_inner g (hodgeTwoFormEigenform3 g o i)
    (hodgeTwoFormEigenform3 g o j)
  rw [hodgeTwoFormEigenform_toL23, hodgeTwoFormEigenform_toL23] at h
  calc
    _ = ⟪twoFormCurvatureShiftedResolventEigenbasis g i,
        twoFormCurvatureShiftedResolventEigenbasis g j⟫_ℝ := by simpa using h.symm
    _ = _ := orthonormal_iff_ite.mp (twoFormCurvatureShiftedResolventEigenbasis g).orthonormal i j

/-- The smooth heat evolution of an actual basis vector is its smooth
representative multiplied by the corresponding heat weight. -/
theorem smoothTwoFormHeatSemigroup_eigenbasis3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {t : ℝ} (ht : 0 < t)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    smoothTwoFormHeatSemigroup3 g o t ht (twoFormCurvatureShiftedResolventEigenbasis g i) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) •
        hodgeTwoFormEigenform3 g o i := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [smoothTwoFormHeatSemigroup_toL23, map_smul, hodgeTwoFormEigenform_toL23]
  exact twoFormHeatSemigroup_apply_basis3 g o ht.le i

end Analysis

end PortSmoothTwoFormEigenbasis

section PortTwoFormHeatEvaluation
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
variable [NeZero (Module.finrank ℝ E)]

private def heatSobolevLinear_TwoFormHeatEvaluation (σ t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ] TensorHs g 0 2 σ :=
  (ccToHsLin g 2 σ).comp ((smoothFormToTensor g).comp (smoothTwoFormHeatSemigroup3 g o t ht))

private theorem heatSobolevLinear_toL2_TwoFormHeatEvaluation {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hσ
        (heatSobolevLinear_TwoFormHeatEvaluation g o σ t ht f) =
      (twoFormHeatSemigroup3 g o t f : TensorL2 0 2 g) := by
  change tensorHsToL2 _ hσ
    (ccTensorToHs g 2 σ (smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f))) = _
  rw [tensorHsToL2_ccTensorToHs]
  exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL23 g o t ht f)

private theorem heatSobolevLinear_continuous_TwoFormHeatEvaluation {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    Continuous (heatSobolevLinear_TwoFormHeatEvaluation g o σ t ht) := by
  let hc := tensorResolventL2_isCompactOperator g 0 2
  let J := tensorHsToL2 hc hσ
  apply (heatSobolevLinear_TwoFormHeatEvaluation g o σ t ht).continuous_of_seq_closed_graph
  intro u x y hux huy
  apply tensorHsToL2_injective hσ
  have hy := (J.continuous.tendsto y).comp huy
  have hy' : Filter.Tendsto
      (fun n => (twoFormHeatSemigroup3 g o t (u n) : TensorL2 0 2 g))
      Filter.atTop (nhds (J y)) := by
    change Filter.Tendsto (fun n => J (heatSobolevLinear_TwoFormHeatEvaluation g o σ t ht (u n)))
      Filter.atTop (nhds (J y)) at hy
    simpa only [J, heatSobolevLinear_toL2_TwoFormHeatEvaluation] using hy
  have hx := (((tensorL2AlternatingProjection g 2).range.subtypeL.comp
    (twoFormHeatSemigroup3 g o t)).continuous.tendsto x).comp hux
  exact (tendsto_nhds_unique hy' hx).trans (heatSobolevLinear_toL2_TwoFormHeatEvaluation g o hσ t ht x).symm

private def heatSobolevCLM_TwoFormHeatEvaluation (σ : ℝ) (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ] TensorHs g 0 2 σ :=
  ⟨heatSobolevLinear_TwoFormHeatEvaluation g o σ t ht, heatSobolevLinear_continuous_TwoFormHeatEvaluation g o hσ t ht⟩

private theorem heat_tensor_uniform_bound_TwoFormHeatEvaluation (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
      riemannianFiberNormSq g 0 2 x
        ((smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f)).toSection x) ≤
          C ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 2
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g 2 3
  let A := heatSobolevCLM_TwoFormHeatEvaluation g o 3 (by norm_num) t ht
  refine ⟨C₀ * C₁ * ‖A‖, by positivity, fun f x => ?_⟩
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f)
  have hp := hpoint S x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 2 j S‖) ≤
      C₁ * (‖A‖ * ‖f‖) := by
    exact (hjet S).trans (mul_le_mul_of_nonneg_left (A.le_opNorm f) hC₁)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 2 j S‖ ^ 2) ≤
      (C₁ * (‖A‖ * ‖f‖)) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (‖A‖ * ‖f‖)) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show 3 ≤ 4 by norm_num)) (fun _ _ _ => sq_nonneg _)).trans hsum)
        (sq_nonneg _))
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem form_tensor_unit_TwoFormHeatEvaluation (α : DifferentialForm I M 2) (x : M) :
    (smoothFormToTensor g α).toSection x (unitZeroSec (I := I) (M := M) x) =
      (α x).toContinuousMultilinearMap := by
  ext v
  change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
    (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
  change (1 : ℝ) • (α x) v = (α x) v
  exact one_smul _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
private theorem form_tensor_fiberNormSq_TwoFormHeatEvaluation (α : DifferentialForm I M 2) (x : M) :
    riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g α).toSection x) =
      2 * metricExteriorInnerAt g x (α x) (α x) := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    form_tensor_unit_TwoFormHeatEvaluation]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    (α x) (fun i => b (j i)) * (α x) (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb (α x) (α x)).symm

omit [NeZero (Module.finrank ℝ E)] in
/-- For each positive time, evaluation of heat flow has one exterior-metric
bound uniform over the manifold and all alternating L² inputs. -/
theorem exists_uniform_twoFormHeat_evaluation_bound3 (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
      metricExteriorInnerAt g x ((smoothTwoFormHeatSemigroup3 g o t ht f) x)
        ((smoothTwoFormHeatSemigroup3 g o t ht f) x) ≤ C ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C, hC, hbound⟩ := heat_tensor_uniform_bound_TwoFormHeatEvaluation g o t ht
  refine ⟨C, hC, fun f x => ?_⟩
  have h := hbound f x
  rw [form_tensor_fiberNormSq_TwoFormHeatEvaluation] at h
  linarith [metricExteriorInnerAt_self_nonneg g x ((smoothTwoFormHeatSemigroup3 g o t ht f) x)]

omit [NeZero (Module.finrank ℝ E)] in
private def heatEvaluationLinear_TwoFormHeatEvaluation (t : ℝ) (ht : 0 < t) (x : M) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) where
  toFun f := (smoothTwoFormHeatSemigroup3 g o t ht f) x
  map_add' f h := by
    change (smoothTwoFormHeatSemigroup3 g o t ht (f + h)) x = _
    rw [map_add]
    rfl
  map_smul' a f := by
    change (smoothTwoFormHeatSemigroup3 g o t ht (a • f)) x = _
    rw [map_smul]
    rfl

omit [NeZero (Module.finrank ℝ E)] in
private theorem heatEvaluationLinear_continuous_TwoFormHeatEvaluation (t : ℝ) (ht : 0 < t) (x : M) :
    Continuous (heatEvaluationLinear_TwoFormHeatEvaluation g o t ht x) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  let D := twoFormMetricData g x
  let F := TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W, F])
  obtain ⟨C, hC, hbound⟩ := heat_tensor_uniform_bound_TwoFormHeatEvaluation g o t ht
  have hL : Continuous (e.toLinearMap.comp (heatEvaluationLinear_TwoFormHeatEvaluation g o t ht x)) := by
    apply AddMonoidHomClass.continuous_of_bound _ C
    intro f
    change ‖e (heatEvaluationLinear_TwoFormHeatEvaluation g o t ht x f)‖ ≤ C * ‖f‖
    have h := hbound f x
    have hn : ‖e (heatEvaluationLinear_TwoFormHeatEvaluation g o t ht x f)‖ ^ 2 =
        riemannianFiberNormSq g 0 2 x
          ((smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f)).toSection x) := by
      rw [← real_inner_self_eq_norm_sq, ← MetricFiberData.ofInnerProductSpace_inner, he]
      rw [riemannianFiberNormSq_eq_tensorInnerPointwise,
        tensorInnerPointwise_eq_inner0S, form_tensor_unit_TwoFormHeatEvaluation]
      rfl
    rw [← hn] at h
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
      (by simpa only [mul_pow] using h)
  have h := e.symm.continuous.comp hL
  change Continuous (fun f => e.symm (e (heatEvaluationLinear_TwoFormHeatEvaluation g o t ht x f))) at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

omit [NeZero (Module.finrank ℝ E)] in
/-- Evaluation at a point of the actual smooth positive-time heat output,
bundled as a continuous linear map on alternating L² two-forms. -/
def twoFormHeatEvaluation3 (t : ℝ) (ht : 0 < t) (x : M) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  ⟨heatEvaluationLinear_TwoFormHeatEvaluation g o t ht x, heatEvaluationLinear_continuous_TwoFormHeatEvaluation g o t ht x⟩

omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem twoFormHeatEvaluation_apply3 (t : ℝ) (ht : 0 < t) (x : M)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatEvaluation3 g o t ht x f = (smoothTwoFormHeatSemigroup3 g o t ht f) x := rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- Heat evaluation has a single exterior-metric bound at every time bounded
away from zero, uniformly over the manifold and all alternating L² inputs. -/
theorem exists_uniform_twoFormHeat_evaluation_bound_Ici3 (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (hat : a ≤ t)
      (f : (tensorL2AlternatingProjection g 2).range) (x : M),
      metricExteriorInnerAt g x ((smoothTwoFormHeatSemigroup3 g o t (ha.trans_le hat) f) x)
        ((smoothTwoFormHeatSemigroup3 g o t (ha.trans_le hat) f) x) ≤ C ^ 2 * ‖f‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_twoFormHeat_evaluation_bound3 g o a ha
  refine ⟨C, hC, fun t hat f x => ?_⟩
  have he : smoothTwoFormHeatSemigroup3 g o t (ha.trans_le hat) f =
      smoothTwoFormHeatSemigroup3 g o a ha (twoFormHeatSemigroup3 g o (t - a) f) := by
    have h := smoothTwoFormHeatSemigroup_apply_add3 g o a (t - a) ha
      (sub_nonneg.mpr hat) f
    simpa only [show a + (t - a) = t by ring] using h
  rw [he]
  exact (hbound (twoFormHeatSemigroup3 g o (t - a) f) x).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _)
        ((twoFormHeatSemigroup3 g o).norm_apply_le (sub_nonneg.mpr hat) f) 2)
      (sq_nonneg C))

end Analysis

end PortTwoFormHeatEvaluation


section PortTwoFormHeatKernel
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The adjoint of heat evaluation for the actual tensor fiber metric and
its matching completed tensor L² inner product. -/
def twoFormHeatEvaluationAdjoint3 (t : ℝ) (ht : 0 < t) (x : M) :
    (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  let X := (tensorL2AlternatingProjection g 2).range
  let F := TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
  let A : X →L[ℝ] F := twoFormHeatEvaluation3 g o t ht x
  let B : F →ₗ[ℝ] (X →L[ℝ] ℝ) :=
    { toFun v := ((twoFormMetricData g x).innerCLM v).comp A
      map_add' v w := by
        ext f
        change (twoFormMetricData g x).inner (v + w) (A f) =
          (twoFormMetricData g x).inner v (A f) + (twoFormMetricData g x).inner w (A f)
        simp only [MetricFiberData.inner, map_add, LinearMap.add_apply]
      map_smul' c v := by
        ext f
        change (twoFormMetricData g x).inner (c • v) (A f) =
          c * (twoFormMetricData g x).inner v (A f)
        simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul] }
  ((InnerProductSpace.toDual ℝ X).symm.toLinearEquiv.toLinearMap.comp B).toContinuousLinearMap

/-- The defining adjoint identity uses the actual metric at the evaluated point. -/
theorem twoFormHeatEvaluationAdjoint_inner3 (t : ℝ) (ht : 0 < t) (x : M)
    (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (f : (tensorL2AlternatingProjection g 2).range) :
    ⟪twoFormHeatEvaluationAdjoint3 g o t ht x v, f⟫_ℝ =
      (twoFormMetricData g x).inner v (twoFormHeatEvaluation3 g o t ht x f) := by
  unfold twoFormHeatEvaluationAdjoint3
  change ⟪(InnerProductSpace.toDual ℝ (tensorL2AlternatingProjection g 2).range).symm
    (((twoFormMetricData g x).innerCLM v).comp (twoFormHeatEvaluation3 g o t ht x)), f⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- The heat kernel acts between the actual two-form fibers. The adjoint and
L² space both use the tensor metric, twice the exterior metric. -/
def twoFormHeatKernel3 (t : ℝ) (ht : 0 < t) (x y : M) :
    (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
      (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (twoFormHeatEvaluation3 g o (t / 2) (half_pos ht) x).comp
    (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) y)

/-- Pairing the heat kernel is the Hilbert pairing of its two evaluation adjoints. -/
theorem twoFormHeatKernel_inner3 (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner (twoFormHeatKernel3 g o t ht x y v) w =
      ⟪twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) y v,
        twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) x w⟫_ℝ := by
  rw [(twoFormMetricData g x).inner_comm, real_inner_comm,
    twoFormHeatEvaluationAdjoint_inner3]
  rfl

/-- Swapping the two points gives the fiber-metric adjoint of the heat kernel. -/
theorem twoFormHeatKernel_adjoint3 (t : ℝ) (ht : 0 < t) (x y : M) :
    MetricFiberData.adjoint (twoFormMetricData g y) (twoFormMetricData g x)
      (twoFormHeatKernel3 g o t ht x y).toLinearMap =
        (twoFormHeatKernel3 g o t ht y x).toLinearMap := by
  apply LinearMap.ext
  intro w
  apply (twoFormMetricData g y).flat.injective
  ext v
  change (twoFormMetricData g y).inner _ v = (twoFormMetricData g y).inner _ v
  rw [MetricFiberData.adjoint_inner, (twoFormMetricData g x).inner_comm]
  change (twoFormMetricData g x).inner (twoFormHeatKernel3 g o t ht x y v) w =
    (twoFormMetricData g y).inner (twoFormHeatKernel3 g o t ht y x w) v
  rw [twoFormHeatKernel_inner3, twoFormHeatKernel_inner3, real_inner_comm]

/-- The diagonal heat kernel is positive for the actual fiber metric. -/
theorem twoFormHeatKernel_inner_self_nonneg3 (t : ℝ) (ht : 0 < t) (x : M)
    (v : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    0 ≤ (twoFormMetricData g x).inner (twoFormHeatKernel3 g o t ht x x v) v := by
  rw [twoFormHeatKernel_inner3]
  exact real_inner_self_nonneg

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem fiber_inner_eq_two_exterior_TwoFormHeatKernel (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

private theorem kernel_row_pair_TwoFormHeatKernel (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner w (twoFormHeatKernel3 g o t ht x y v) =
      (twoFormMetricData g y).inner v
        ((smoothTwoFormHeatSemigroup3 g o (t / 2) (half_pos ht)
          (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) x w)) y) := by
  rw [(twoFormMetricData g x).inner_comm, twoFormHeatKernel_inner3,
    twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluation_apply3]

omit [I.Boundaryless] in
private theorem smooth_inner_integral_TwoFormHeatKernel (α β : DifferentialForm I M 2) :
    ⟪smoothFormToAlternatingL2 g 2 α, smoothFormToAlternatingL2 g 2 β⟫_ℝ =
      ∫ y, (twoFormMetricData g y).inner (α y) (β y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  rw [smoothFormToAlternatingL2_inner]
  simp_rw [fiber_inner_eq_two_exterior_TwoFormHeatKernel]
  change 2 * (∫ y, metricExteriorInnerAt g y (α y) (β y)
    ∂riemannianVolumeMeasure (I := I) (M := M) g) = _
  exact (integral_const_mul _ _).symm

private theorem continuous_kernel_apply_TwoFormHeatKernel (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) :
    Continuous (fun y => twoFormHeatKernel3 g o t ht x y (α y)) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
  let D := twoFormMetricData g x
  have hc (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
      Continuous (fun y => D.inner w (twoFormHeatKernel3 g o t ht x y (α y))) := by
    simp_rw [D, kernel_row_pair_TwoFormHeatKernel, fiber_inner_eq_two_exterior_TwoFormHeatKernel]
    exact continuous_const.mul (contMDiff_metricExteriorInnerAt g α _).continuous
  have he : (fun y => twoFormHeatKernel3 g o t ht x y (α y)) =
      fun y => ∑ i, D.inner (D.flat.symm (b.coord i))
        (twoFormHeatKernel3 g o t ht x y (α y)) • b i := by
    funext y
    simpa only [MetricFiberData.inner, LinearEquiv.apply_symm_apply, Module.Basis.coord_apply]
      using (b.sum_repr (twoFormHeatKernel3 g o t ht x y (α y))).symm
  rw [he]
  exact continuous_finsetSum _ (fun i _ => (hc _).smul continuous_const)

/-- Every smooth input gives an integrable section of the fixed output fiber. -/
theorem integrable_twoFormHeatKernel_apply3 (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) :
    Integrable (fun y => twoFormHeatKernel3 g o t ht x y (α y))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (continuous_kernel_apply_TwoFormHeatKernel g o t ht x α).continuousOn.integrableOn_compact
    isCompact_univ

private theorem kernel_integral_pair_TwoFormHeatKernel (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (∫ y, (twoFormMetricData g x).inner w (twoFormHeatKernel3 g o t ht x y (α y))
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    (twoFormMetricData g x).inner w
      ((smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 α)) x) := by
  simp_rw [kernel_row_pair_TwoFormHeatKernel]
  rw [← smooth_inner_integral_TwoFormHeatKernel, smoothTwoFormHeatSemigroup_toL23]
  have hs := (twoFormHeatSemigroup_isSelfAdjoint3 g o (half_pos ht).le).isSymmetric
    (smoothFormToAlternatingL2 g 2 α)
    (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) x w)
  change ⟪twoFormHeatSemigroup3 g o (t / 2) (smoothFormToAlternatingL2 g 2 α),
      twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) x w⟫_ℝ =
    ⟪smoothFormToAlternatingL2 g 2 α, twoFormHeatSemigroup3 g o (t / 2)
      (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) x w)⟫_ℝ at hs
  rw [← hs, real_inner_comm, twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluation_apply3]
  have h := smoothTwoFormHeatSemigroup_apply_add3 g o (t / 2) (t / 2)
    (half_pos ht) (half_pos ht).le (smoothFormToAlternatingL2 g 2 α)
  have he : t / 2 + t / 2 = t := by ring
  simpa only [he] using (congrArg (fun β : DifferentialForm I M 2 =>
    (twoFormMetricData g x).inner w (β x)) h).symm

/-- Integrating the canonical kernel recovers the actual smooth heat output. -/
theorem twoFormHeatKernel_integral3 (t : ℝ) (ht : 0 < t) (x : M)
    (α : DifferentialForm I M 2) :
    (∫ y, twoFormHeatKernel3 g o t ht x y (α y)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
        (smoothTwoFormHeatSemigroup3 g o t ht (smoothFormToAlternatingL2 g 2 α)) x := by
  apply (twoFormMetricData g x).flat.injective
  ext w
  change (twoFormMetricData g x).inner _ w = (twoFormMetricData g x).inner _ w
  rw [(twoFormMetricData g x).inner_comm _ w, (twoFormMetricData g x).inner_comm _ w]
  calc
    _ = ∫ y, (twoFormMetricData g x).inner w (twoFormHeatKernel3 g o t ht x y (α y))
        ∂riemannianVolumeMeasure (I := I) (M := M) g :=
      (((twoFormMetricData g x).innerCLM w).integral_comp_comm
        (integrable_twoFormHeatKernel_apply3 g o t ht x α)).symm
    _ = _ := kernel_integral_pair_TwoFormHeatKernel g o t ht x α w

end Analysis

end PortTwoFormHeatKernel


section PortTwoFormHeatKernelSpectral
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private local instance twoFormFiberFiniteDimensional (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

private abbrev Mode_TwoFormHeatKernelSpectral (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

/-- The complete smooth eigenbasis expands every matrix coefficient of the
actual heat kernel in the matching tensor fiber metric. -/
theorem hasSum_twoFormHeatKernel_inner3 (t : ℝ) (ht : 0 < t) (x y : M)
    (v : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ)
    (w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    HasSum (fun i : Mode_TwoFormHeatKernelSpectral g =>
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        (twoFormMetricData g y).inner v (hodgeTwoFormEigenform3 g o i y) *
        (twoFormMetricData g x).inner (hodgeTwoFormEigenform3 g o i x) w)
      ((twoFormMetricData g x).inner (twoFormHeatKernel3 g o t ht x y v) w) := by
  rw [twoFormHeatKernel_inner3]
  apply ((twoFormCurvatureShiftedResolventEigenbasis g).hasSum_inner_mul_inner
    (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) y v)
    (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) x w)).congr_fun
  intro i
  change _ = ⟪twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) y v,
      twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ *
    ⟪twoFormCurvatureShiftedResolventEigenbasis g i,
      twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) x w⟫_ℝ
  rw [← real_inner_comm (twoFormCurvatureShiftedResolventEigenbasis g i)
    (twoFormHeatEvaluationAdjoint3 g o (t / 2) (half_pos ht) x w)]
  rw [twoFormHeatEvaluationAdjoint_inner3, twoFormHeatEvaluationAdjoint_inner3]
  simp only [twoFormHeatEvaluation_apply3,
    smoothTwoFormHeatSemigroup_eigenbasis3, DifferentialForm.smul_apply]
  rw [(twoFormMetricData g x).inner_comm (hodgeTwoFormEigenform3 g o i x) w]
  simp only [MetricFiberData.inner, map_smul, smul_eq_mul]
  have hw : Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * (t / 2)) ^ 2 =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← hw]
  ring

end Analysis

end PortTwoFormHeatKernelSpectral


section PortTwoFormHeatJetBound
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
variable [NeZero (Module.finrank ℝ E)]

private def heatSobolevLinear_TwoFormHeatJetBound (σ t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ] TensorHs g 0 2 σ :=
  (ccToHsLin g 2 σ).comp ((smoothFormToTensor g).comp (smoothTwoFormHeatSemigroup3 g o t ht))

private theorem heatSobolevLinear_toL2_TwoFormHeatJetBound {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hσ
        (heatSobolevLinear_TwoFormHeatJetBound g o σ t ht f) =
      (twoFormHeatSemigroup3 g o t f : TensorL2 0 2 g) := by
  change tensorHsToL2 _ hσ
    (ccTensorToHs g 2 σ (smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f))) = _
  rw [tensorHsToL2_ccTensorToHs]
  exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL23 g o t ht f)

private theorem heatSobolevLinear_continuous_TwoFormHeatJetBound {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    Continuous (heatSobolevLinear_TwoFormHeatJetBound g o σ t ht) := by
  let hc := tensorResolventL2_isCompactOperator g 0 2
  let J := tensorHsToL2 hc hσ
  apply (heatSobolevLinear_TwoFormHeatJetBound g o σ t ht).continuous_of_seq_closed_graph
  intro u x y hux huy
  apply tensorHsToL2_injective hσ
  have hy := (J.continuous.tendsto y).comp huy
  have hy' : Filter.Tendsto
      (fun n => (twoFormHeatSemigroup3 g o t (u n) : TensorL2 0 2 g))
      Filter.atTop (nhds (J y)) := by
    change Filter.Tendsto (fun n => J (heatSobolevLinear_TwoFormHeatJetBound g o σ t ht (u n)))
      Filter.atTop (nhds (J y)) at hy
    simpa only [J, heatSobolevLinear_toL2_TwoFormHeatJetBound] using hy
  have hx := (((tensorL2AlternatingProjection g 2).range.subtypeL.comp
    (twoFormHeatSemigroup3 g o t)).continuous.tendsto x).comp hux
  exact (tendsto_nhds_unique hy' hx).trans (heatSobolevLinear_toL2_TwoFormHeatJetBound g o hσ t ht x).symm

private def heatSobolevCLM_TwoFormHeatJetBound (σ : ℝ) (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ] TensorHs g 0 2 σ :=
  ⟨heatSobolevLinear_TwoFormHeatJetBound g o σ t ht, heatSobolevLinear_continuous_TwoFormHeatJetBound g o hσ t ht⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- Every covariant derivative of positive-time heat flow has an intrinsic
bound uniform over the manifold and all alternating L² inputs. The constant
may depend on the derivative order and the positive time. -/
theorem exists_uniform_twoFormHeat_covariantDerivative_bound3
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
      riemannianFiberNormSq g 0 (2 + n) x
        ((iteratedCovGrad g 0 2 n
          (smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f))).toSection x) ≤
        C ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (2 + n)
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g (2 + n) 3
  obtain ⟨C₂, hC₂, hgrad⟩ := ccGrad_le g 2 n 3
  let A := heatSobolevCLM_TwoFormHeatJetBound g o ((3 + n : ℕ) : ℝ) (by positivity) t ht
  refine ⟨C₀ * C₁ * C₂ * ‖A‖, by positivity, fun f x => ?_⟩
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f)
  let D := iteratedCovGrad g 0 2 n S
  have hp := hpoint D x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖) ≤
      C₁ * (C₂ * (‖A‖ * ‖f‖)) := by
    refine (hjet D).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    exact (hgrad S).trans (mul_le_mul_of_nonneg_left (A.le_opNorm f) hC₂)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖ ^ 2) ≤
      (C₁ * (C₂ * (‖A‖ * ‖f‖))) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (C₂ * (‖A‖ * ‖f‖))) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show 3 ≤ 4 by norm_num)) (fun _ _ _ => sq_nonneg _)).trans hsum)
        (sq_nonneg _))
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] in
/-- On every compact subset of a fixed chart, each coordinate derivative of
positive-time heat flow is uniformly bounded by the original L² input norm. -/
theorem exists_twoFormHeat_chartDerivative_bound3
    (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (t : ℝ) (ht : 0 < t)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKsub : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 2).range) y, y ∈ K →
      ‖iteratedFDeriv ℝ m
        (tensorComponentEuclideanChart g 0 2
          (smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f)) α Fin.elim0 J) y‖ ≤
        C * ‖f‖ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let k : ℕ := 3 + m
  have hk : 2 * k > Module.finrank ℝ E + 2 * m := by rw [o.dimension_eq]; dsimp [k]; omega
  obtain ⟨C₀, hC₀, hchart⟩ := rawPullR_jet_le g 0 2 α Fin.elim0 J m k hk hK hKsub
  obtain ⟨C₁, hC₁, hpou⟩ := exists_toHs_norm_le_iteratedCovGrad_tensorL2Norm_sum g 0 2 (2 * k)
  obtain ⟨C₂, hC₂, hjet⟩ := hsJet_le g 2 (2 * (2 * k))
  let A := heatSobolevCLM_TwoFormHeatJetBound g o ((2 * (2 * k) : ℕ) : ℝ) (by positivity) t ht
  refine ⟨C₀ * C₁ * C₂ * ‖A‖, by positivity, fun f y hy => ?_⟩
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup3 g o t ht f)
  have hS := hpou S
  simp only [DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm] at hS
  have hJ := (hjet S).trans (mul_le_mul_of_nonneg_left (A.le_opNorm f) hC₂)
  calc
    _ ≤ C₀ * ‖IntrinsicSobolev.SmoothCcTensor.toHs (2 * k) S‖ := hchart S y hy
    _ ≤ C₀ * (C₁ * (C₂ * (‖A‖ * ‖f‖))) :=
      mul_le_mul_of_nonneg_left
        (hS.trans (mul_le_mul_of_nonneg_left hJ hC₁)) hC₀
    _ = _ := by ring

end Analysis

end PortTwoFormHeatJetBound


section PortTwoFormHeatSummability
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff

namespace Analysis
private theorem shifted_polynomial_bound_TwoFormHeatSummability {K C L : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    K * (L + C + 2) ^ 8 ≤ (K * (C + 2) ^ 8) * (L + 1) ^ 8 := by
  have hcmp : L + C + 2 ≤ (C + 2) * (L + 1) := by
    nlinarith [mul_nonneg hL hC]
  calc
    _ ≤ K * ((C + 2) * (L + 1)) ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcmp 8) hK
    _ = _ := by rw [mul_pow]; ring

private theorem finite_sublevels_of_nonneg_TwoFormHeatSummability {ι : Type*} (rate : ι → ℝ)
    (hn : ∀ i, 0 ≤ rate i) (hf : ∀ L : ℝ, 0 ≤ L → {i | rate i ≤ L}.Finite) :
    ∀ L : ℝ, {i | rate i ≤ L}.Finite := by
  intro L
  by_cases hL : 0 ≤ L
  · exact hf L hL
  · have he : {i | rate i ≤ L} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (lt_of_not_ge hL).trans_le (hn i)
    rw [he]
    exact Set.finite_empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- A polynomial bound for actual Hodge eigenmodes, with multiplicity.
The exponent is sufficient for heat summability and is not asserted sharp. -/
theorem exists_twoFormEigenmodes_polynomial_count3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 ≤ L →
      (Nat.card {i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) |
        (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) ≤ L} : ℝ) ≤
      K * (L + 1) ^ 8 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨K, hK, hcount⟩ := tensorEigen_counting_le g
  let : NormedAddCommGroup (DifferentialGeometry.Integral.L2.TensorL2 0 2 g) := inferInstance
  let : NormedSpace ℝ (DifferentialGeometry.Integral.L2.TensorL2 0 2 g) := inferInstance
  have hexp : weylSobolevExp (E := E) = 8 := by
    rw [weylSobolevExp, o.dimension_eq]
  refine ⟨K * (‖tensorL2TwoFormCurvaturePotential g‖ + 2) ^ 8,
    by positivity, fun L hL => ?_⟩
  have hrough := hcount (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2)
  rw [hexp, Real.rpow_natCast] at hrough
  calc
    _ ≤ (Nat.card {i : TensorEigenIdx g 0 2 |
        1 + TensorEigenIdx.lambda i < L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2} : ℝ) := by
      exact_mod_cast twoFormEigenmodes_count_le_roughModeCount3 g o hL
    _ ≤ K * (L + ‖tensorL2TwoFormCurvaturePotential g‖ + 2) ^ 8 := hrough
    _ ≤ _ := shifted_polynomial_bound_TwoFormHeatSummability hK.le (norm_nonneg _) hL

/-- The heat weights of the actual two-form Hodge spectrum are summable for
all positive times, including all multiplicities. -/
theorem summable_twoFormHeat_weights3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
      Real.exp (-t * ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)))) := by
  let J := Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))
  let rate : J → ℝ := fun i =>
    (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  have hn : ∀ i : J, 0 ≤ rate i := fun i =>
    twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3 g o i.1.property
  have hf : ∀ L : ℝ, {i : J | rate i ≤ L}.Finite :=
    finite_sublevels_of_nonneg_TwoFormHeatSummability rate hn (fun L hL => twoFormEigenmodes_le_finite3 g o hL)
  obtain ⟨K, _, hcount⟩ := exists_twoFormEigenmodes_polynomial_count3 g o
  exact Real.summable_exp_neg_mul_of_polynomial_count rate hn hf K 8 hcount ht


/-- Every nonnegative integer moment of the actual Hodge spectrum has a
summable heat weight at positive time. -/
theorem summable_twoFormHeat_moments3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Summable (fun i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
      ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) ^ m *
        Real.exp (-t * ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)))) := by
  exact Real.summable_pow_mul_exp_neg_mul_of_halfTime _
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg3
      g o i.1.property) ht (summable_twoFormHeat_weights3 g o (by positivity)) m

end Analysis

end PortTwoFormHeatSummability


section PortTwoFormHeatKernelSmoothness
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff Topology Bundle

namespace Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)

private abbrev HeatMode_TwoFormHeatKernelSmoothness (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))
private abbrev Eucl_TwoFormHeatKernelSmoothness := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
private def eigenChart_TwoFormHeatKernelSmoothness (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E))
    (i : HeatMode_TwoFormHeatKernelSmoothness g) : Eucl_TwoFormHeatKernelSmoothness (E := E) → ℝ :=
  tensorComponentEuclideanChart g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
    α Fin.elim0 J

private theorem weighted_eigenChart_jet_bound_TwoFormHeatKernelSmoothness
    (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (s : ℝ) (hs : 0 < s) {K : Set (Eucl_TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : HeatMode_TwoFormHeatKernelSmoothness g) y, y ∈ K →
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) *
        ‖iteratedFDeriv ℝ m (eigenChart_TwoFormHeatKernelSmoothness g o α J i) y‖ ≤ C := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C, hC, hbound⟩ := exists_twoFormHeat_chartDerivative_bound3 g o α J m s hs hK hKsub
  refine ⟨C, hC, fun i y hy => ?_⟩
  have h := hbound (twoFormCurvatureShiftedResolventEigenbasis g i) y hy
  rw [(twoFormCurvatureShiftedResolventEigenbasis g).orthonormal.norm_eq_one i, mul_one] at h
  rw [smoothTwoFormHeatSemigroup_eigenbasis3, map_smul] at h
  have he : tensorComponentEuclideanChart g 0 2
      (Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) •
        smoothFormToTensor g (hodgeTwoFormEigenform3 g o i)) α Fin.elim0 J =
      fun z => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) •
        eigenChart_TwoFormHeatKernelSmoothness g o α J i z := by
    funext z
    simp only [tensorComponentEuclideanChart, Function.comp_apply,
      tensorChartComponentRaw_smul, eigenChart_TwoFormHeatKernelSmoothness, smul_eq_mul]
  rw [he, iteratedFDeriv_const_smul_apply'] at h
  · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
  exact (rawPullR_contDiffAt g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
    α Fin.elim0 J (hKsub hy)).of_le (by exact_mod_cast le_top)

private def cooledChart_TwoFormHeatKernelSmoothness (s : ℝ) (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E))
    (i : HeatMode_TwoFormHeatKernelSmoothness g) : Eucl_TwoFormHeatKernelSmoothness (E := E) → ℝ :=
  fun z => Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) *
    eigenChart_TwoFormHeatKernelSmoothness g o α J i z

private theorem cooledChart_contDiffOn_TwoFormHeatKernelSmoothness (s : ℝ) (α : M)
    (J : Fin 2 → Fin (Module.finrank ℝ E)) (i : HeatMode_TwoFormHeatKernelSmoothness g) :
    ContDiffOn ℝ ∞ (cooledChart_TwoFormHeatKernelSmoothness g o s α J i) (chartTargetEuclid (I := I) α) :=
  contDiffOn_const.mul (rawPullR_contDiffOn g 0 2
    (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i)) α Fin.elim0 J)

private theorem cooledChart_jet_bound_TwoFormHeatKernelSmoothness
    (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (s : ℝ) (hs : 0 < s) {K : Set (Eucl_TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : HeatMode_TwoFormHeatKernelSmoothness g) y, y ∈ K →
      ‖iteratedFDeriv ℝ m (cooledChart_TwoFormHeatKernelSmoothness g o s α J i) y‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := weighted_eigenChart_jet_bound_TwoFormHeatKernelSmoothness g o α J m s hs hK hKsub
  refine ⟨C, hC, fun i y hy => ?_⟩
  change ‖iteratedFDeriv ℝ m (fun z => Real.exp (-((i.1 : ℝ)⁻¹ -
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * s) • eigenChart_TwoFormHeatKernelSmoothness g o α J i z) y‖ ≤ C
  rw [iteratedFDeriv_const_smul_apply']
  · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hb i y hy
  exact (rawPullR_contDiffAt g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
    α Fin.elim0 J (hKsub hy)).of_le (by exact_mod_cast le_top)

private theorem norm_iteratedFDeriv_comp_contraction_le_TwoFormHeatKernelSmoothness
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → ℝ} {O : Set X}
    (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O) (L : Y →L[ℝ] X) (hL : ‖L‖ ≤ 1)
    (m : ℕ) {z : Y} (hz : L z ∈ O) :
    ‖iteratedFDeriv ℝ m (f ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ m f (L z)‖ := by
  have hpre := hO.preimage L.continuous
  have he := L.iteratedFDerivWithin_comp_right hf hO.uniqueDiffOn
    hpre.uniqueDiffOn hz (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hz,
    iteratedFDerivWithin_of_isOpen m hO hz] at he
  rw [he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg L) (fun _ _ => hL))

private theorem cooledChart_pair_jet_bound_TwoFormHeatKernelSmoothness
    (α β : M) (J Q : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (s : ℝ) (hs : 0 < s) {K L : Set (Eucl_TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) (M := M) β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : HeatMode_TwoFormHeatKernelSmoothness g) z, z ∈ K ×ˢ L →
      ‖iteratedFDeriv ℝ m (fun q : Eucl_TwoFormHeatKernelSmoothness (E := E) × Eucl_TwoFormHeatKernelSmoothness (E := E) =>
        cooledChart_TwoFormHeatKernelSmoothness g o s α J i q.1 * cooledChart_TwoFormHeatKernelSmoothness g o s β Q i q.2) z‖ ≤ C := by
  choose A hA hleft using fun j : ℕ => cooledChart_jet_bound_TwoFormHeatKernelSmoothness g o α J j s hs hK hKsub
  choose B hB hright using fun j : ℕ => cooledChart_jet_bound_TwoFormHeatKernelSmoothness g o β Q j s hs hL hLsub
  refine ⟨∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * A j * B (m - j),
    Finset.sum_nonneg (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA j))
      (hB (m - j))), fun i z hz => ?_⟩
  let Oα := chartTargetEuclid (I := I) (M := M) α
  let Oβ := chartTargetEuclid (I := I) (M := M) β
  have hO : IsOpen (Oα ×ˢ Oβ) := (chartTargetEuclid_isOpen α).prod (chartTargetEuclid_isOpen β)
  have hzO : z ∈ Oα ×ˢ Oβ := ⟨hKsub hz.1, hLsub hz.2⟩
  have hf : ContDiffOn ℝ ∞
      (fun q : Eucl_TwoFormHeatKernelSmoothness (E := E) × Eucl_TwoFormHeatKernelSmoothness (E := E) => cooledChart_TwoFormHeatKernelSmoothness g o s α J i q.1) (Oα ×ˢ Oβ) :=
    (cooledChart_contDiffOn_TwoFormHeatKernelSmoothness g o s α J i).comp
    (contDiffOn_fst (s := Oα ×ˢ Oβ)) (fun _ h => h.1)
  have hh : ContDiffOn ℝ ∞
      (fun q : Eucl_TwoFormHeatKernelSmoothness (E := E) × Eucl_TwoFormHeatKernelSmoothness (E := E) => cooledChart_TwoFormHeatKernelSmoothness g o s β Q i q.2) (Oα ×ˢ Oβ) :=
    (cooledChart_contDiffOn_TwoFormHeatKernelSmoothness g o s β Q i).comp
    (contDiffOn_snd (s := Oα ×ˢ Oβ)) (fun _ h => h.2)
  have hb := norm_iteratedFDerivWithin_mul_le hf hh hO.uniqueDiffOn hzO
    (n := m) (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hO hzO] at hb
  refine hb.trans (Finset.sum_le_sum fun j _ => ?_)
  have hl : ‖iteratedFDeriv ℝ j
      (fun q : Eucl_TwoFormHeatKernelSmoothness (E := E) × Eucl_TwoFormHeatKernelSmoothness (E := E) => cooledChart_TwoFormHeatKernelSmoothness g o s α J i q.1) z‖ ≤ A j :=
    (norm_iteratedFDeriv_comp_contraction_le_TwoFormHeatKernelSmoothness (chartTargetEuclid_isOpen α)
      (cooledChart_contDiffOn_TwoFormHeatKernelSmoothness g o s α J i) (ContinuousLinearMap.fst ℝ (Eucl_TwoFormHeatKernelSmoothness (E := E)) (Eucl_TwoFormHeatKernelSmoothness (E := E)))
      (ContinuousLinearMap.norm_fst_le ..) j hzO.1).trans (hleft j i z.1 hz.1)
  have hr : ‖iteratedFDeriv ℝ (m - j)
      (fun q : Eucl_TwoFormHeatKernelSmoothness (E := E) × Eucl_TwoFormHeatKernelSmoothness (E := E) => cooledChart_TwoFormHeatKernelSmoothness g o s β Q i q.2) z‖ ≤ B (m - j) :=
    (norm_iteratedFDeriv_comp_contraction_le_TwoFormHeatKernelSmoothness (chartTargetEuclid_isOpen β)
      (cooledChart_contDiffOn_TwoFormHeatKernelSmoothness g o s β Q i) (ContinuousLinearMap.snd ℝ (Eucl_TwoFormHeatKernelSmoothness (E := E)) (Eucl_TwoFormHeatKernelSmoothness (E := E)))
      (ContinuousLinearMap.norm_snd_le ..) (m - j) hzO.2).trans (hright (m - j) i z.2 hz.2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)) hr
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hA j))

private def chartHeatMode_TwoFormHeatKernelSmoothness (t : ℝ) (α β : M)
    (J Q : Fin 2 → Fin (Module.finrank ℝ E)) (i : HeatMode_TwoFormHeatKernelSmoothness g) :
    Eucl_TwoFormHeatKernelSmoothness (E := E) × Eucl_TwoFormHeatKernelSmoothness (E := E) → ℝ := fun z =>
  Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
    (eigenChart_TwoFormHeatKernelSmoothness g o α J i z.1 * eigenChart_TwoFormHeatKernelSmoothness g o β Q i z.2)

private theorem chartHeatMode_contDiffOn_TwoFormHeatKernelSmoothness (t : ℝ) (α β : M)
    (J Q : Fin 2 → Fin (Module.finrank ℝ E)) (i : HeatMode_TwoFormHeatKernelSmoothness g) :
    ContDiffOn ℝ ∞ (chartHeatMode_TwoFormHeatKernelSmoothness g o t α β J Q i)
      (chartTargetEuclid (I := I) α ×ˢ chartTargetEuclid (I := I) β) := by
  apply contDiffOn_const.mul
  exact ((rawPullR_contDiffOn g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
    α Fin.elim0 J).comp contDiffOn_fst (fun _ h => h.1)).mul
    ((rawPullR_contDiffOn g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
      β Fin.elim0 Q).comp contDiffOn_snd (fun _ h => h.2))

private theorem chartHeatMode_jet_majorant_TwoFormHeatKernelSmoothness
    (α β : M) (J Q : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (t : ℝ) (ht : 0 < t) {K L : Set (Eucl_TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) (M := M) β) :
    ∃ v : HeatMode_TwoFormHeatKernelSmoothness g → ℝ, Summable v ∧ ∀ i z, z ∈ K ×ˢ L →
      ‖iteratedFDeriv ℝ m (chartHeatMode_TwoFormHeatKernelSmoothness g o t α β J Q i) z‖ ≤ v i := by
  obtain ⟨C, _, hbound⟩ := cooledChart_pair_jet_bound_TwoFormHeatKernelSmoothness g o α β J Q m
    (t / 4) (by positivity) hK hL hKsub hLsub
  refine ⟨fun i => C * Real.exp (-(t / 2) *
    ((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))),
    (summable_twoFormHeat_weights3 g o (half_pos ht)).mul_left C, fun i z hz => ?_⟩
  let r := (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
  have he : chartHeatMode_TwoFormHeatKernelSmoothness g o t α β J Q i = fun q =>
      Real.exp (-(t / 2) * r) •
        (cooledChart_TwoFormHeatKernelSmoothness g o (t / 4) α J i q.1 * cooledChart_TwoFormHeatKernelSmoothness g o (t / 4) β Q i q.2) := by
    funext q
    change Real.exp (-r * t) * (_ * _) = _
    have hexp : Real.exp (-(t / 2) * r) * Real.exp (-r * (t / 4)) *
        Real.exp (-r * (t / 4)) = Real.exp (-r * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    dsimp only [cooledChart_TwoFormHeatKernelSmoothness]
    rw [smul_eq_mul, ← hexp]
    ring
  rw [he, iteratedFDeriv_const_smul_apply']
  · simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hbound i z hz)
      (Real.exp_pos (-(t / 2) * r)).le
  have hO := (chartTargetEuclid_isOpen (I := I) α).prod (chartTargetEuclid_isOpen (I := I) β)
  exact (((cooledChart_contDiffOn_TwoFormHeatKernelSmoothness g o (t / 4) α J i).comp contDiffOn_fst (fun _ h => h.1)).mul
    ((cooledChart_contDiffOn_TwoFormHeatKernelSmoothness g o (t / 4) β Q i).comp contDiffOn_snd (fun _ h => h.2)))
    |>.contDiffAt (hO.mem_nhds ⟨hKsub hz.1, hLsub hz.2⟩) |>.of_le (by exact_mod_cast le_top)

private theorem joint_chart_series_contDiffOn_TwoFormHeatKernelSmoothness
    (α β : M) (J Q : Fin 2 → Fin (Module.finrank ℝ E))
    (t : ℝ) (ht : 0 < t) {K L U V : Set (Eucl_TwoFormHeatKernelSmoothness (E := E))}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKsub : K ⊆ chartTargetEuclid (I := I) (M := M) α)
    (hLsub : L ⊆ chartTargetEuclid (I := I) (M := M) β)
    (hU : IsOpen U) (hV : IsOpen V) (hUc : Convex ℝ U) (hVc : Convex ℝ V)
    (hUne : U.Nonempty) (hVne : V.Nonempty) (hUK : U ⊆ K) (hVL : V ⊆ L) :
    ContDiffOn ℝ ∞ (fun z => ∑' i : HeatMode_TwoFormHeatKernelSmoothness g, chartHeatMode_TwoFormHeatKernelSmoothness g o t α β J Q i z) (U ×ˢ V) := by
  choose v hv hb using fun k => chartHeatMode_jet_majorant_TwoFormHeatKernelSmoothness g o α β J Q k t ht hK hL hKsub hLsub
  obtain ⟨x, hx⟩ := hUne
  obtain ⟨y, hy⟩ := hVne
  refine DifferentialGeometry.Analysis.contDiffOn_tsum (v := v)
    (hU.prod hV).uniqueDiffOn (hUc.prod hVc) (fun i => ?_)
    (fun k _ => hv k) (fun k i z hz _ => ?_) (x₀ := (x, y)) ⟨hx, hy⟩
  · exact (chartHeatMode_contDiffOn_TwoFormHeatKernelSmoothness g o t α β J Q i).mono
      (fun z hz => ⟨hKsub (hUK hz.1), hLsub (hVL hz.2)⟩)
  · rw [iteratedFDerivWithin_of_isOpen k (hU.prod hV) hz]
    exact hb k i z ⟨hUK hz.1, hVL hz.2⟩

private theorem joint_chart_series_contDiffAt_TwoFormHeatKernelSmoothness
    (α β : M) (J Q : Fin 2 → Fin (Module.finrank ℝ E))
    (t : ℝ) (ht : 0 < t) {z : Eucl_TwoFormHeatKernelSmoothness (E := E) × Eucl_TwoFormHeatKernelSmoothness (E := E)}
    (hz : z ∈ chartTargetEuclid (I := I) α ×ˢ chartTargetEuclid (I := I) β) :
    ContDiffAt ℝ ∞ (fun w => ∑' i : HeatMode_TwoFormHeatKernelSmoothness g, chartHeatMode_TwoFormHeatKernelSmoothness g o t α β J Q i w) z := by
  obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp (chartTargetEuclid_isOpen (I := I) α) z.1 hz.1
  obtain ⟨s, hs, hbs⟩ := Metric.isOpen_iff.mp (chartTargetEuclid_isOpen (I := I) β) z.2 hz.2
  have hKr : Metric.closedBall z.1 (r / 2) ⊆ chartTargetEuclid (I := I) α := by
    intro x hx
    apply hbr
    rw [Metric.mem_ball]
    have hd := Metric.mem_closedBall.mp hx
    linarith
  have hLs : Metric.closedBall z.2 (s / 2) ⊆ chartTargetEuclid (I := I) β := by
    intro y hy
    apply hbs
    rw [Metric.mem_ball]
    have hd := Metric.mem_closedBall.mp hy
    linarith
  have hc := joint_chart_series_contDiffOn_TwoFormHeatKernelSmoothness g o α β J Q t ht
    (isCompact_closedBall z.1 (r / 2)) (isCompact_closedBall z.2 (s / 2)) hKr hLs
    (U := Metric.ball z.1 (r / 2)) (V := Metric.ball z.2 (s / 2))
    Metric.isOpen_ball Metric.isOpen_ball (convex_ball _ _) (convex_ball _ _)
    ⟨z.1, Metric.mem_ball_self (half_pos hr)⟩ ⟨z.2, Metric.mem_ball_self (half_pos hs)⟩
    Metric.ball_subset_closedBall Metric.ball_subset_closedBall
  exact hc.contDiffAt (prod_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr))
    (Metric.ball_mem_nhds _ (half_pos hs)))

private theorem elementary_basis_repr_TwoFormHeatKernelSmoothness {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] {d k : ℕ}
    (B : Module.Basis (Fin d) ℝ X) (a : X [⋀^Fin k]→L[ℝ] ℝ) (P : Fin k ↪o Fin d) :
    (ContinuousAlternatingMap.elementaryCovectorBasis B).repr a P = a (B ∘ P) := by
  classical
  have h := congrArg (fun v : X [⋀^Fin k]→L[ℝ] ℝ => v (B ∘ P))
    ((ContinuousAlternatingMap.elementaryCovectorBasis B).sum_repr a)
  have hd (Q : Fin k ↪o Fin d) :
      Fin.multiKroneckerDelta (⇑Q) (⇑P) = if Q = P then (1 : ℝ) else 0 := by
    split_ifs with hQP
    · subst Q
      simpa using Fin.multiKroneckerDelta_comp_perm (R := ℝ) P.injective (Equiv.refl (Fin k))
    · exact Fin.multiKroneckerDelta_eq_zero (Equiv.Perm.orderEmb_ne_comp_perm hQP)
  simpa only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.elementaryCovectorBasis_apply,
    ContinuousAlternatingMap.elementaryCovector_basis_eval B B.cDualBasis B.cDualBasis_apply_self,
    hd, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] using h

private abbrev AltFiber_TwoFormHeatKernelSmoothness (x : M) := TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ
private abbrev AltModel_TwoFormHeatKernelSmoothness := E [⋀^Fin 2]→L[ℝ] ℝ
private local instance (x : M) : FiniteDimensional ℝ (AltFiber_TwoFormHeatKernelSmoothness (I := I) x) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : FiniteDimensional ℝ (AltModel_TwoFormHeatKernelSmoothness (E := E)) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private abbrev WedgeIndex_TwoFormHeatKernelSmoothness := Fin 2 ↪o Fin (Module.finrank ℝ E)
private def wedgeModelBasis_TwoFormHeatKernelSmoothness : Module.Basis (WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) ℝ (AltModel_TwoFormHeatKernelSmoothness (E := E)) :=
  ContinuousAlternatingMap.elementaryCovectorBasis (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
private abbrev altTriv_TwoFormHeatKernelSmoothness (α : M) :=
  trivializationAt (AltModel_TwoFormHeatKernelSmoothness (E := E)) (AltFiber_TwoFormHeatKernelSmoothness (I := I)) α

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem altTriv_base_TwoFormHeatKernelSmoothness {α x : M} (hx : x ∈ (chartAt H α).source) :
    x ∈ (altTriv_TwoFormHeatKernelSmoothness (I := I) α).baseSet := by
  change x ∈ (chartAt H α).source ∩ Set.univ
  exact ⟨hx, Set.mem_univ x⟩

omit [I.Boundaryless] [T2Space M] in
private theorem raw_form_chart_component_TwoFormHeatKernelSmoothness (a : DifferentialForm I M 2) (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (P : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) :
    (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr ((altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x (a x)) P =
      tensorChartComponentRaw g 0 2 (smoothFormToTensor g a) α Fin.elim0 P x := by
  rw [wedgeModelBasis_TwoFormHeatKernelSmoothness, elementary_basis_repr_TwoFormHeatKernelSmoothness,
    (altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt_apply_of_mem ℝ (altTriv_base_TwoFormHeatKernelSmoothness hx)]
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  rw [tensorChartComponentRaw_eq_chartFrame g 0 2 (smoothFormToTensor g a) α hx Fin.elim0 P]
  change (a x) (fun j => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber α (P j) x) =
    (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (chartFrameBasisModel (I := I) (M := M) α x 0 Fin.elim0)) •
      (a x) (fun j => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber α (P j) x)
  erw [MixedSection.eval₀_apply, chartFrameBasisModel_apply, Fin.prod_univ_zero, one_smul]

private theorem metric_pairing_hasSum_functional_TwoFormHeatKernelSmoothness
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {ι : Type*} (D : MetricFiberData A) (F : MetricFiberData B)
    (K : B →L[ℝ] A) (u : ι → A) (v : ι → B) (c : ι → ℝ)
    (hs : ∀ b a, HasSum (fun i => c i * F.inner b (v i) * D.inner (u i) a)
      (D.inner (K b) a)) (l : A →ₗ[ℝ] ℝ) (b : B) :
    HasSum (fun i => c i * F.inner b (v i) * l (u i)) (l (K b)) := by
  have hl (a : A) : D.inner a (D.flat.symm l) = l a := by
    rw [D.inner_comm]
    change D.flat (D.flat.symm l) a = l a
    rw [D.flat.apply_symm_apply]
  simpa only [hl] using hs b (D.flat.symm l)

private theorem metric_kernel_coordinate_sum_TwoFormHeatKernelSmoothness
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {ι κ : Type*} [Fintype κ] (D : MetricFiberData A) (F : MetricFiberData B)
    (K : B →L[ℝ] A) (u : ι → A) (v : ι → B) (c : ι → ℝ)
    (hs : ∀ b a, HasSum (fun i => c i * F.inner b (v i) * D.inner (u i) a)
      (D.inner (K b) a)) (l : A →ₗ[ℝ] ℝ) (Bv : Module.Basis κ ℝ B)
    (S : κ → ℝ) (hS : ∀ q, HasSum (fun i => c i * l (u i) * Bv.repr (v i) q) (S q))
    (b : B) : l (K b) = ∑ q, S q * F.inner b (Bv q) := by
  classical
  have hk := metric_pairing_hasSum_functional_TwoFormHeatKernelSmoothness D F K u v c hs l b
  have hsum := hasSum_sum (s := Finset.univ) (fun q _ => (hS q).mul_right (F.inner b (Bv q)))
  apply hk.unique
  convert hsum using 1
  ext i
  have hv := congrArg (F.flat b) (Bv.sum_repr (v i))
  simp only [map_sum, map_smul, smul_eq_mul] at hv
  calc
    c i * F.inner b (v i) * l (u i) =
        (c i * l (u i)) * ∑ q, Bv.repr (v i) q * F.inner b (Bv q) := by
      change c i * F.flat b (v i) * l (u i) = _
      rw [← hv]
      simp only [MetricFiberData.inner]
      ring
    _ = ∑ q, c i * l (u i) * Bv.repr (v i) q * F.inner b (Bv q) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring

private def localWedge_TwoFormHeatKernelSmoothness (α : M) (P : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) (x : M) : AltFiber_TwoFormHeatKernelSmoothness (I := I) x :=
  (altTriv_TwoFormHeatKernelSmoothness (I := I) α).symmL ℝ x (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E) P)

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem localWedge_contMDiffAt_TwoFormHeatKernelSmoothness (α : M) (P : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) {x : M}
    (hx : x ∈ (altTriv_TwoFormHeatKernelSmoothness (I := I) α).baseSet) :
    ContMDiffAt I (I.prod 𝓘(ℝ, AltModel_TwoFormHeatKernelSmoothness (E := E))) ∞
      (fun y => TotalSpace.mk' (AltModel_TwoFormHeatKernelSmoothness (E := E)) y (localWedge_TwoFormHeatKernelSmoothness (I := I) α P y)) x := by
  apply ((altTriv_TwoFormHeatKernelSmoothness (I := I) α).contMDiffAt_section_iff hx).mpr
  apply (contMDiffAt_const (c := wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E) P)).congr_of_eventuallyEq
  filter_upwards [(altTriv_TwoFormHeatKernelSmoothness (I := I) α).open_baseSet.mem_nhds hx] with y hy
  rw [localWedge_TwoFormHeatKernelSmoothness, ← (altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt_apply_of_mem ℝ hy,
    (altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt_symmL hy]

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem metric_fiber_inner_exterior_TwoFormHeatKernelSmoothness (x : M)
    (v w : AltFiber_TwoFormHeatKernelSmoothness (I := I) x) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem localWedge_gram_contMDiffAt_TwoFormHeatKernelSmoothness (α : M) (P Q : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) {x : M}
    (hx : x ∈ (altTriv_TwoFormHeatKernelSmoothness (I := I) α).baseSet) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y =>
      (twoFormMetricData g y).inner (localWedge_TwoFormHeatKernelSmoothness (I := I) α P y) (localWedge_TwoFormHeatKernelSmoothness (I := I) α Q y)) x := by
  let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toNormedAddCommGroupOfTopology
  let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) :=
    fun y => (tangentMetricData g y).metric.toInnerProductSpaceOfTopology
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I) :=
    ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  have hi := ((Bundle.contMDiff_alternatingRiemannianMetric_inner
    (IB := I) (n := ∞) (F := E) (TangentSpace I) 2) x).clm_bundle_apply₂
    (localWedge_contMDiffAt_TwoFormHeatKernelSmoothness α P hx) (localWedge_contMDiffAt_TwoFormHeatKernelSmoothness α Q hx)
  have he (y : M) (v w : AltFiber_TwoFormHeatKernelSmoothness (I := I) y) :
      (twoFormMetricData g y).inner v w =
        (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) 2).inner y v w := by
    rw [metric_fiber_inner_exterior_TwoFormHeatKernelSmoothness, metricExteriorInnerAt_eq_inv_factorial_alternatingInner]
    norm_num
    ring
  simp only [Bundle.contMDiffAt_totalSpace] at hi
  have hs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y =>
      (Bundle.alternatingRiemannianMetric (F := E) (TangentSpace I) 2).inner y
        (localWedge_TwoFormHeatKernelSmoothness (I := I) α P y) (localWedge_TwoFormHeatKernelSmoothness (I := I) α Q y)) x := hi.2
  exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun y => he y _ _))

private def rawHeatMatrix_TwoFormHeatKernelSmoothness (t : ℝ) (α β : M)
    (P Q : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) (z : M × M) : ℝ :=
  ∑' i : HeatMode_TwoFormHeatKernelSmoothness g,
    Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
      (tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
          α Fin.elim0 P z.1 *
        tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
          β Fin.elim0 Q z.2)

private theorem eigenChart_at_chart_TwoFormHeatKernelSmoothness (α : M) {x : M}
    (hx : x ∈ (chartAt H α).source) (P : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) (i : HeatMode_TwoFormHeatKernelSmoothness g) :
    eigenChart_TwoFormHeatKernelSmoothness g o α P i (toEuclidean (E := E) (extChartAt I α x)) =
      tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
        α Fin.elim0 P x := by
  simp only [eigenChart_TwoFormHeatKernelSmoothness, tensorComponentEuclideanChart, Function.comp_apply,
    symm_toEuclidean_symm_toEuclidean_extChartAt α hx]

private theorem rawHeatMatrix_hasSum_TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P Q : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) {x y : M}
    (hx : x ∈ (chartAt H α).source) (hy : y ∈ (chartAt H β).source) :
    HasSum (fun i : HeatMode_TwoFormHeatKernelSmoothness g =>
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        (tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
            α Fin.elim0 P x *
          tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
            β Fin.elim0 Q y)) (rawHeatMatrix_TwoFormHeatKernelSmoothness g o t α β P Q (x, y)) := by
  let a := toEuclidean (E := E) (extChartAt I α x)
  let b := toEuclidean (E := E) (extChartAt I β y)
  have ha := toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) α hx
  have hb := toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) β hy
  obtain ⟨v, hv, hbound⟩ := chartHeatMode_jet_majorant_TwoFormHeatKernelSmoothness g o α β P Q 0 t ht
    (isCompact_singleton (x := a)) (isCompact_singleton (x := b))
    (Set.singleton_subset_iff.mpr ha) (Set.singleton_subset_iff.mpr hb)
  have hs : Summable (fun i : HeatMode_TwoFormHeatKernelSmoothness g => chartHeatMode_TwoFormHeatKernelSmoothness g o t α β P Q i (a, b)) :=
    Summable.of_norm_bounded hv (fun i => by
      simpa only [norm_iteratedFDeriv_zero] using hbound i (a, b) ⟨rfl, rfl⟩)
  have he (i : HeatMode_TwoFormHeatKernelSmoothness g) : chartHeatMode_TwoFormHeatKernelSmoothness g o t α β P Q i (a, b) =
      Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
        (tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
            α Fin.elim0 P x *
          tensorChartComponentRaw g 0 2 (smoothFormToTensor g (hodgeTwoFormEigenform3 g o i))
            β Fin.elim0 Q y) := by
    simp only [chartHeatMode_TwoFormHeatKernelSmoothness, a, b, eigenChart_at_chart_TwoFormHeatKernelSmoothness g o α hx, eigenChart_at_chart_TwoFormHeatKernelSmoothness g o β hy]
  exact (hs.congr he).hasSum

private theorem rawHeatMatrix_contMDiffAt_center_TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P Q : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (rawHeatMatrix_TwoFormHeatKernelSmoothness g o t α β P Q) (α, β) := by
  let a := toEuclidean (E := E) (extChartAt I α α)
  let b := toEuclidean (E := E) (extChartAt I β β)
  have hG := joint_chart_series_contDiffAt_TwoFormHeatKernelSmoothness g o α β P Q t ht
    (z := (a, b)) ⟨toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) α (mem_chart_source H α),
      toEuclidean_extChartAt_mem_chartTargetEuclid (I := I) β (mem_chart_source H β)⟩
  let F : M × M → Eucl_TwoFormHeatKernelSmoothness (E := E) × Eucl_TwoFormHeatKernelSmoothness (E := E) := fun z =>
    (toEuclidean (E := E) (extChartAt I α z.1), toEuclidean (E := E) (extChartAt I β z.2))
  have hα : ContMDiffAt I 𝓘(ℝ, Eucl_TwoFormHeatKernelSmoothness (E := E)) ∞
      (fun x => toEuclidean (E := E) (extChartAt I α x)) α :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.contMDiffAt.comp α
      (contMDiffAt_extChartAt (I := I))
  have hβ : ContMDiffAt I 𝓘(ℝ, Eucl_TwoFormHeatKernelSmoothness (E := E)) ∞
      (fun y => toEuclidean (E := E) (extChartAt I β y)) β :=
    (toEuclidean (E := E)).toContinuousLinearMap.contMDiff.contMDiffAt.comp β
      (contMDiffAt_extChartAt (I := I))
  have hF : ContMDiffAt (I.prod I) 𝓘(ℝ, Eucl_TwoFormHeatKernelSmoothness (E := E) × Eucl_TwoFormHeatKernelSmoothness (E := E)) ∞ F (α, β) :=
    (hα.comp (α, β) contMDiffAt_fst).prodMk_space (hβ.comp (α, β) contMDiffAt_snd)
  apply (hG.comp_contMDiffAt (f := F) (x := (α, β)) hF).congr_of_eventuallyEq
  have hnx := (continuous_fst.tendsto (α, β))
    ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  have hny := (continuous_snd.tendsto (α, β))
    ((chartAt H β).open_source.mem_nhds (mem_chart_source H β))
  filter_upwards [hnx, hny] with z hx hy
  apply tsum_congr
  intro i
  simp only [F, chartHeatMode_TwoFormHeatKernelSmoothness, eigenChart_at_chart_TwoFormHeatKernelSmoothness g o α hx,
    eigenChart_at_chart_TwoFormHeatKernelSmoothness g o β hy]

private theorem kernel_chart_coordinate_eq_TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P J : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) {x y : M}
    (hx : x ∈ (chartAt H α).source) (hy : y ∈ (chartAt H β).source) :
    (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr ((altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x
      (twoFormHeatKernel3 g o t ht x y (localWedge_TwoFormHeatKernelSmoothness (I := I) β J y))) P =
      ∑ Q, rawHeatMatrix_TwoFormHeatKernelSmoothness g o t α β P Q (x, y) *
        (twoFormMetricData g y).inner (localWedge_TwoFormHeatKernelSmoothness (I := I) β J y) (localWedge_TwoFormHeatKernelSmoothness (I := I) β Q y) := by
  classical
  let l : AltFiber_TwoFormHeatKernelSmoothness (I := I) x →ₗ[ℝ] ℝ :=
    ((wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).coord P).comp
      ((altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x).toLinearMap
  let By : Module.Basis (WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) ℝ (AltFiber_TwoFormHeatKernelSmoothness (I := I) y) :=
    (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).map
      ((altTriv_TwoFormHeatKernelSmoothness (I := I) β).continuousLinearEquivAt ℝ y (altTriv_base_TwoFormHeatKernelSmoothness hy)).symm.toLinearEquiv
  have hBy (Q : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) : By Q = localWedge_TwoFormHeatKernelSmoothness (I := I) β Q y := by
    change ((altTriv_TwoFormHeatKernelSmoothness (I := I) β).continuousLinearEquivAt ℝ y (altTriv_base_TwoFormHeatKernelSmoothness hy)).symm
      (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E) Q) = _
    rw [(altTriv_TwoFormHeatKernelSmoothness (I := I) β).symm_continuousLinearEquivAt_eq (altTriv_base_TwoFormHeatKernelSmoothness hy)]
    rfl
  have hrepr (a : AltFiber_TwoFormHeatKernelSmoothness (I := I) y) (Q : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) :
      By.repr a Q = (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr
        ((altTriv_TwoFormHeatKernelSmoothness (I := I) β).continuousLinearMapAt ℝ y a) Q := by
    simp only [By, Module.Basis.map_repr, LinearEquiv.trans_apply,
      ContinuousLinearEquiv.coe_symm_toLinearEquiv, ContinuousLinearEquiv.symm_symm]
    rw [(altTriv_TwoFormHeatKernelSmoothness (I := I) β).coe_continuousLinearEquivAt_eq (altTriv_base_TwoFormHeatKernelSmoothness hy)]
  have hS (Q : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) :
      HasSum (fun i : HeatMode_TwoFormHeatKernelSmoothness g =>
        Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
          l (hodgeTwoFormEigenform3 g o i x) * By.repr (hodgeTwoFormEigenform3 g o i y) Q)
        (rawHeatMatrix_TwoFormHeatKernelSmoothness g o t α β P Q (x, y)) := by
    convert rawHeatMatrix_hasSum_TwoFormHeatKernelSmoothness g o t ht α β P Q hx hy using 1
    ext i
    change _ * ((wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr
      ((altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x (hodgeTwoFormEigenform3 g o i x)) P) *
        By.repr (hodgeTwoFormEigenform3 g o i y) Q = _
    rw [hrepr, raw_form_chart_component_TwoFormHeatKernelSmoothness g _ α hx, raw_form_chart_component_TwoFormHeatKernelSmoothness g _ β hy]
    ring
  have hk := metric_kernel_coordinate_sum_TwoFormHeatKernelSmoothness (twoFormMetricData g x) (twoFormMetricData g y)
    (twoFormHeatKernel3 g o t ht x y) (fun i : HeatMode_TwoFormHeatKernelSmoothness g => hodgeTwoFormEigenform3 g o i x)
    (fun i : HeatMode_TwoFormHeatKernelSmoothness g => hodgeTwoFormEigenform3 g o i y)
    (fun i : HeatMode_TwoFormHeatKernelSmoothness g => Real.exp
      (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t))
    (fun v w => hasSum_twoFormHeatKernel_inner3 g o t ht x y v w)
    l By (fun Q => rawHeatMatrix_TwoFormHeatKernelSmoothness g o t α β P Q (x, y)) hS (localWedge_TwoFormHeatKernelSmoothness (I := I) β J y)
  change (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr
    ((altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ x
      (twoFormHeatKernel3 g o t ht x y (localWedge_TwoFormHeatKernelSmoothness (I := I) β J y))) P = _ at hk
  simpa only [hBy] using hk

private def kernelInChart_TwoFormHeatKernelSmoothness (t : ℝ) (ht : 0 < t) (α β : M) (z : M × M) :
    AltModel_TwoFormHeatKernelSmoothness (E := E) →L[ℝ] AltModel_TwoFormHeatKernelSmoothness (E := E) :=
  ((altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ z.1).comp
    ((twoFormHeatKernel3 g o t ht z.1 z.2).comp ((altTriv_TwoFormHeatKernelSmoothness (I := I) β).symmL ℝ z.2))

private theorem rawHeatMatrix_gram_sum_contMDiffAt_TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P J : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M =>
      ∑ Q : WedgeIndex_TwoFormHeatKernelSmoothness (E := E), rawHeatMatrix_TwoFormHeatKernelSmoothness g o t α β P Q z *
        (twoFormMetricData g z.2).inner (localWedge_TwoFormHeatKernelSmoothness (I := I) β J z.2)
          (localWedge_TwoFormHeatKernelSmoothness (I := I) β Q z.2)) (α, β) := by
  classical
  have hterm (Q : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) :
      ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M =>
        rawHeatMatrix_TwoFormHeatKernelSmoothness g o t α β P Q z *
          (twoFormMetricData g z.2).inner (localWedge_TwoFormHeatKernelSmoothness (I := I) β J z.2)
            (localWedge_TwoFormHeatKernelSmoothness (I := I) β Q z.2)) (α, β) := by
    have hgram : ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z : M × M =>
        (twoFormMetricData g z.2).inner (localWedge_TwoFormHeatKernelSmoothness (I := I) β J z.2)
          (localWedge_TwoFormHeatKernelSmoothness (I := I) β Q z.2)) (α, β) :=
      (localWedge_gram_contMDiffAt_TwoFormHeatKernelSmoothness g β J Q (altTriv_base_TwoFormHeatKernelSmoothness (mem_chart_source H β))).comp
        (f := fun z : M × M => z.2) (α, β) contMDiffAt_snd
    exact (rawHeatMatrix_contMDiffAt_center_TwoFormHeatKernelSmoothness g o t ht α β P Q).mul hgram
  exact contMDiffAt_finsetSum (t := Finset.univ) (fun Q _ => hterm Q)

private theorem kernelInChart_coordinate_contMDiffAt_TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (P J : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, ℝ) ∞ (fun z =>
      (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr
        (kernelInChart_TwoFormHeatKernelSmoothness g o t ht α β z (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E) J)) P) (α, β) := by
  classical
  have hs := rawHeatMatrix_gram_sum_contMDiffAt_TwoFormHeatKernelSmoothness g o t ht α β P J
  apply hs.congr_of_eventuallyEq
  have hnx := (continuous_fst.tendsto (α, β))
    ((chartAt H α).open_source.mem_nhds (mem_chart_source H α))
  have hny := (continuous_snd.tendsto (α, β))
    ((chartAt H β).open_source.mem_nhds (mem_chart_source H β))
  filter_upwards [hnx, hny] with z hx hy
  change (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr
    ((altTriv_TwoFormHeatKernelSmoothness (I := I) α).continuousLinearMapAt ℝ z.1
      (twoFormHeatKernel3 g o t ht z.1 z.2 (localWedge_TwoFormHeatKernelSmoothness (I := I) β J z.2))) P = _
  exact kernel_chart_coordinate_eq_TwoFormHeatKernelSmoothness g o t ht α β P J (x := z.1) (y := z.2) hx hy

private theorem kernelInChart_basis_contMDiffAt_TwoFormHeatKernelSmoothness
    (t : ℝ) (ht : 0 < t) (α β : M) (J : WedgeIndex_TwoFormHeatKernelSmoothness (E := E)) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, AltModel_TwoFormHeatKernelSmoothness (E := E)) ∞
      (fun z => kernelInChart_TwoFormHeatKernelSmoothness g o t ht α β z (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E) J)) (α, β) := by
  let e := (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).equivFunL
  have hc : ContMDiffAt (I.prod I) 𝓘(ℝ, WedgeIndex_TwoFormHeatKernelSmoothness (E := E) → ℝ) ∞
      (fun z => e (kernelInChart_TwoFormHeatKernelSmoothness g o t ht α β z (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E) J))) (α, β) :=
    contMDiffAt_pi_space.mpr (fun P => kernelInChart_coordinate_contMDiffAt_TwoFormHeatKernelSmoothness g o t ht α β P J)
  convert e.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp (α, β) hc using 1
  funext z
  exact (e.symm_apply_apply _).symm

private theorem kernelInChart_contMDiffAt_TwoFormHeatKernelSmoothness (t : ℝ) (ht : 0 < t) (α β : M) :
    ContMDiffAt (I.prod I) 𝓘(ℝ, AltModel_TwoFormHeatKernelSmoothness (E := E) →L[ℝ] AltModel_TwoFormHeatKernelSmoothness (E := E)) ∞
      (kernelInChart_TwoFormHeatKernelSmoothness g o t ht α β) (α, β) := by
  classical
  apply contMDiffAt_clm_of_pointwise
  intro v
  have hs : ContMDiffAt (I.prod I) 𝓘(ℝ, AltModel_TwoFormHeatKernelSmoothness (E := E)) ∞ (fun z =>
      ∑ J : WedgeIndex_TwoFormHeatKernelSmoothness (E := E), (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr v J •
        kernelInChart_TwoFormHeatKernelSmoothness g o t ht α β z (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E) J)) (α, β) :=
    contMDiffAt_finsetSum (fun J _ =>
      (contMDiffAt_const (I := I.prod I) (I' := 𝓘(ℝ, ℝ))
        (c := (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr v J)).smul
      (kernelInChart_basis_contMDiffAt_TwoFormHeatKernelSmoothness g o t ht α β J))
  convert hs using 1
  funext z
  calc
    _ = kernelInChart_TwoFormHeatKernelSmoothness g o t ht α β z
        (∑ J, (wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).repr v J • wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E) J) := by
      rw [(wedgeModelBasis_TwoFormHeatKernelSmoothness (E := E)).sum_repr]
    _ = _ := by simp only [map_sum, map_smul]

private local instance pullbackAltNormed (f : M × M → M) :
    ∀ p, NormedAddCommGroup ((f *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I))) p) :=
  fun p => inferInstanceAs (NormedAddCommGroup (AltFiber_TwoFormHeatKernelSmoothness (I := I) (f p)))

private local instance pullbackAltSpace (f : M × M → M) :
    ∀ p, NormedSpace ℝ ((f *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I))) p) :=
  fun p => inferInstanceAs (NormedSpace ℝ (AltFiber_TwoFormHeatKernelSmoothness (I := I) (f p)))

private local instance kernelHomTopology :
    TopologicalSpace (TotalSpace (AltModel_TwoFormHeatKernelSmoothness (E := E) →L[ℝ] AltModel_TwoFormHeatKernelSmoothness (E := E))
      (fun p : M × M =>
        (((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I))) p) →L[ℝ]
        (((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I))) p))) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    (AltModel_TwoFormHeatKernelSmoothness (E := E)) ((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I)))
    (AltModel_TwoFormHeatKernelSmoothness (E := E)) ((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I)))

private local instance kernelHomFiber :
    FiberBundle (AltModel_TwoFormHeatKernelSmoothness (E := E) →L[ℝ] AltModel_TwoFormHeatKernelSmoothness (E := E))
      (fun p : M × M =>
        (((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I))) p) →L[ℝ]
        (((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I))) p)) :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id ℝ)
    (AltModel_TwoFormHeatKernelSmoothness (E := E)) ((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I)))
    (AltModel_TwoFormHeatKernelSmoothness (E := E)) ((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ (AltFiber_TwoFormHeatKernelSmoothness (I := I)))

/-- At each fixed positive time, the actual two-form heat kernel is a jointly
smooth section of the Hom bundle from the second pulled-back fiber to the first. -/
def twoFormHeatKernelSection3 (t : ℝ) (ht : 0 < t) :
    ContMDiffSection (I.prod I)
      ((E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun p : M × M =>
        (((ContMDiffMap.snd : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ
          (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) p) →L[ℝ]
        (((ContMDiffMap.fst : C^∞⟮I.prod I, M × M; I, M⟯) *ᵖ
          (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)) p)) :=
  ⟨fun p => twoFormHeatKernel3 g o t ht p.1 p.2, by
    intro p
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    apply (kernelInChart_contMDiffAt_TwoFormHeatKernelSmoothness g o t ht p.1 p.2).congr_of_eventuallyEq
    have hnx := (continuous_fst.tendsto p)
      ((chartAt H p.1).open_source.mem_nhds (mem_chart_source H p.1))
    have hny := (continuous_snd.tendsto p)
      ((chartAt H p.2).open_source.mem_nhds (mem_chart_source H p.2))
    filter_upwards [hnx, hny] with z hx hy
    apply ContinuousLinearMap.ext
    intro v
    let ex := altTriv_TwoFormHeatKernelSmoothness (I := I) p.1
    let ey := altTriv_TwoFormHeatKernelSmoothness (I := I) p.2
    let fx : C^∞⟮I.prod I, M × M; I, M⟯ := ContMDiffMap.fst
    let fy : C^∞⟮I.prod I, M × M; I, M⟯ := ContMDiffMap.snd
    have hx' : z.1 ∈ ex.baseSet := altTriv_base_TwoFormHeatKernelSmoothness hx
    have hy' : z.2 ∈ ey.baseSet := altTriv_base_TwoFormHeatKernelSmoothness hy
    have hpx : z ∈ (ex.pullback fx).baseSet := hx'
    have hpy : z ∈ (ey.pullback fy).baseSet := hy'
    change (ex.pullback fx).continuousLinearMapAt ℝ z
      (twoFormHeatKernel3 g o t ht z.1 z.2 ((ey.pullback fy).symmL ℝ z v)) =
        ex.continuousLinearMapAt ℝ z.1
          (twoFormHeatKernel3 g o t ht z.1 z.2 (ey.symmL ℝ z.2 v))
    have hsymm : (ey.pullback fy).symmL ℝ z v = ey.symmL ℝ z.2 v := by
      rw [(ey.pullback fy).symmL_apply hpy, ey.symmL_apply hy',
        (ey.pullback fy).symm_apply hpy]
      rfl
    rw [hsymm]
    erw [(ex.pullback fx).continuousLinearMapAt_apply_of_mem ℝ hpx]⟩

/-- The smooth section is exactly the kernel constructed from heat evaluation. -/
@[simp] theorem twoFormHeatKernelSection_apply3 (t : ℝ) (ht : 0 < t) (p : M × M) :
    twoFormHeatKernelSection3 g o t ht p = twoFormHeatKernel3 g o t ht p.1 p.2 := rfl

end Analysis

end PortTwoFormHeatKernelSmoothness

end IndexTheory
