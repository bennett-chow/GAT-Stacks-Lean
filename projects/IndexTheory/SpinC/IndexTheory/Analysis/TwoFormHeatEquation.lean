import IndexTheory.Analysis.TwoFormHeatSemigroupEigenforms
import IndexTheory.Analysis.HodgeLaplacianTwoFormL2
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.TimeDerivative

/-! # The actual two-form heat equation on the self-adjoint L² domain -/
noncomputable section
open Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis

private theorem resolvent_diagonal_derivative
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
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The bounded positive-time derivative of the actual two-form heat semigroup. -/
def twoFormHeatSemigroupDeriv (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  abstractSpectralSemigroupDerivCLM (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o i.1.property) t ht

private theorem heatDerivative_repr_apply {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range)
    (i : Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    (twoFormCurvatureShiftedResolventEigenbasis g).repr
        (twoFormHeatSemigroupDeriv g o t ht f) i =
      (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) *
        Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)) *
        (twoFormCurvatureShiftedResolventEigenbasis g).repr f i :=
  abstractSpectralSemigroupDeriv_repr_apply (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun j => (j.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun j => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o j.1.property) ht f i

private theorem heat_resolvent_derivative {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormCurvatureShiftedResolvent g
        ((‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormHeatSemigroup g o t f -
          twoFormHeatSemigroupDeriv g o t ht f) = twoFormHeatSemigroup g o t f := by
  refine resolvent_diagonal_derivative
    (twoFormCurvatureShiftedResolventEigenbasis g)
    (twoFormCurvatureShiftedResolvent g) (twoFormHeatSemigroup g o t)
    (twoFormHeatSemigroupDeriv g o t ht) (fun i => (i.1 : ℝ))
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)
    (twoFormCurvatureShiftedResolvent_repr_apply g) ?_
    (fun i => ne_of_gt (twoFormCurvatureShiftedResolvent_eigenvalue_pos g i.1.property)) f
  intro x i
  exact (heatDerivative_repr_apply g o ht x i).trans
    ((mul_assoc _ _ _).trans
      (congrArg (fun z => -((i.1 : ℝ)⁻¹ -
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * z)
        (twoFormHeatSemigroup_repr_apply g o ht.le x i).symm))

/-- At every positive time heat flow lies in the actual self-adjoint Hodge domain. -/
theorem twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatSemigroup g o t f ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [hodgeLaplacianTwoFormL2_domain]
  exact ⟨(‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormHeatSemigroup g o t f -
    twoFormHeatSemigroupDeriv g o t ht f, heat_resolvent_derivative g o ht f⟩

/-- The self-adjoint Hodge action equals minus the bounded heat derivative. -/
theorem hodgeLaplacianTwoFormL2_heatSemigroup
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 2).range) :
    hodgeLaplacianTwoFormL2 g
        ⟨twoFormHeatSemigroup g o t f,
          twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f⟩ =
      -twoFormHeatSemigroupDeriv g o t ht f := by
  let v := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • twoFormHeatSemigroup g o t f -
    twoFormHeatSemigroupDeriv g o t ht f
  have he : twoFormCurvatureShiftedResolvent g v = twoFormHeatSemigroup g o t f :=
    heat_resolvent_derivative g o ht f
  have ha :
      (⟨twoFormCurvatureShiftedResolvent g v,
        by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨v, rfl⟩⟩ :
          (hodgeLaplacianTwoFormL2 g).domain) =
      ⟨twoFormHeatSemigroup g o t f,
        twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f⟩ := Subtype.ext he
  have h := hodgeLaplacianTwoFormL2_apply_resolvent g v
  rw [ha, he] at h
  rw [h]
  dsimp only [v]
  abel

/-- Heat flow solves the actual Hodge heat equation in L² at every positive time. -/
theorem twoFormHeatSemigroup_hasDerivAt
    {t : ℝ} (ht : 0 < t) (f : (tensorL2AlternatingProjection g 2).range) :
    HasDerivAt (fun s => twoFormHeatSemigroup g o s f)
      (-hodgeLaplacianTwoFormL2 g
        ⟨twoFormHeatSemigroup g o t f,
          twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f⟩) t := by
  rw [hodgeLaplacianTwoFormL2_heatSemigroup g o ht f, neg_neg]
  exact abstractSpectralSemigroup_hasDerivAt (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o i.1.property) ht f

/-- The positive-time derivative has the universal spectral operator-norm bound. -/
theorem twoFormHeatSemigroupDeriv_opNorm_le (t : ℝ) (ht : 0 < t) :
    ‖twoFormHeatSemigroupDeriv g o t ht‖ ≤ 1 / (Real.exp 1 * t) :=
  abstractSpectralSemigroupDerivCLM_opNorm_le (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o i.1.property) t ht

end IndexTheory.Analysis
